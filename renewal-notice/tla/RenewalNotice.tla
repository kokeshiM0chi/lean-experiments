---------------------------- MODULE RenewalNotice ----------------------------
(***************************************************************************)
(* 退会案内アプリの TLA+ モデル                                            *)
(*                                                                         *)
(* Lean 版（../lean/RenewalNotice/Model.lean）と同じアプリを、             *)
(* 「バッチが非同期に、少しずつ進む」モデルとして書いたもの。              *)
(*                                                                         *)
(* Lean 版との違い：                                                       *)
(*   Lean 版では、バッチ1回の実行が1ステップ（途中で他の処理が割り込まない）*)
(*   この版では、C と D を細かい手順に分け、手順の間に他のバッチや         *)
(*   会員の利用再開が割り込めるようにした。D は2つ同時に動くこともある     *)
(*   （タイムアウトしたと判断されて再実行されたが、元の D もまだ動いている）*)
(*                                                                         *)
(* 解説：../docs/11-tla.md                                                 *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS
    Design,           \* 設計："naive"（対策なし）/ "snapshot"（Lean の対策版）/ "atomic"（送信時に確認）
    DInstances,       \* 同時に動きうる D の実行（例：{1, 2}。2 はタイムアウト後の再実行）
    AllowSourceFault  \* 利用ログの故障（記事のシナリオD）を起こしてよいか

ASSUME Design \in {"naive", "snapshot", "atomic"}

Users    == {0, 1, 2}
Renewing == {0, 1, 2}   \* 翌月更新を迎える会員（このモデルでは変わらない）
Today    == 1           \* 今日（前回のサイクルは 0）

VARIABLES
    inactive,   \* 現実：今も使っていない会員の集合（会員が利用を再開すると減る）
    logOk,      \* 現実：利用ログが正常か
    tA, tB, tC, \* 抽出結果の表。[asOf |-> 基準日, rows |-> 会員の集合]
    cPc,        \* C の進み具合："idle" → "readA" → "readB" → "idle"
    cA, cB,     \* C が読み込んだ tA・tB の写し
    dPc,        \* 各 D の進み具合："idle" → "sending" → "done"
    dQueue,     \* 各 D がこれから送る会員の集合
    sent,       \* 配信基盤が受け付けた通知の列。<<宛先, 送った時点で本当に対象者だったか>>
    rA, rB, rC, rD  \* 各ジョブの最後の結果："notRun" / "ok" / "failed"

vars == <<inactive, logOk, tA, tB, tC, cPc, cA, cB, dPc, dQueue, sent, rA, rB, rC, rD>>

(***************************************************************************)
(* 補助の定義                                                              *)
(***************************************************************************)

\* 本当の通知対象：使っていない、かつ、翌月更新を迎える
IsTarget(u) == u \in inactive /\ u \in Renewing

\* すでに送った会員の集合
SentUsers == { sent[i][1] : i \in 1..Len(sent) }

(***************************************************************************)
(* 初期状態：Lean 版の init と同じ                                         *)
(* 前回（基準日 0）の表が残ったまま、今日（基準日 1）のサイクルを始める    *)
(*   会員0：翌月更新だが、最近利用を再開した → 対象外                      *)
(*   会員1・2：翌月更新で、今も使っていない → 対象                         *)
(***************************************************************************)
Init ==
    /\ inactive = {1, 2}
    /\ logOk    = TRUE
    /\ tA = [asOf |-> 0, rows |-> {0, 1}]
    /\ tB = [asOf |-> 0, rows |-> {0}]
    /\ tC = [asOf |-> 0, rows |-> {0}]
    /\ cPc = "idle"
    /\ cA = [asOf |-> 0, rows |-> {}]
    /\ cB = [asOf |-> 0, rows |-> {}]
    /\ dPc    = [i \in DInstances |-> "idle"]
    /\ dQueue = [i \in DInstances |-> {}]
    /\ sent   = << >>
    /\ rA = "notRun" /\ rB = "notRun" /\ rC = "notRun" /\ rD = "notRun"

(***************************************************************************)
(* バッチ A：利用ログから、使っていない会員を抜き出す（1ステップ）          *)
(* ログが壊れていると 0 件になる                                           *)
(***************************************************************************)
RunA ==
    /\ tA' = [asOf |-> Today, rows |-> IF logOk THEN inactive ELSE {}]
    /\ rA' = "ok"
    /\ UNCHANGED <<inactive, logOk, tB, tC, cPc, cA, cB, dPc, dQueue, sent, rB, rC, rD>>

(***************************************************************************)
(* バッチ B：翌月更新を迎える会員を抜き出す（1ステップ）                    *)
(***************************************************************************)
RunB ==
    /\ tB' = [asOf |-> Today, rows |-> Renewing]
    /\ rB' = "ok"
    /\ UNCHANGED <<inactive, logOk, tA, tC, cPc, cA, cB, dPc, dQueue, sent, rA, rC, rD>>

(***************************************************************************)
(* バッチ C：tA と tB の共通部分を tC にする（3ステップに分ける）           *)
(*   1. tA を読む  2. tB を読む  3. tC に書く                              *)
(* 手順の間に、A や B が表を書き換えることがある                            *)
(***************************************************************************)
CReadA ==
    /\ cPc = "idle"
    /\ cA' = tA
    /\ cPc' = "readA"
    /\ UNCHANGED <<inactive, logOk, tA, tB, tC, cB, dPc, dQueue, sent, rA, rB, rC, rD>>

CReadB ==
    /\ cPc = "readA"
    /\ cB' = tB
    /\ cPc' = "readB"
    /\ UNCHANGED <<inactive, logOk, tA, tB, tC, cA, dPc, dQueue, sent, rA, rB, rC, rD>>

\* naive は読んだ表の日付を確認せず、tC に今日の日付を付ける。
\* snapshot・atomic は、読んだ表がどちらも今日のものでなければ失敗する。
CWrite ==
    /\ cPc = "readB"
    /\ cPc' = "idle"
    /\ IF Design = "naive" \/ (cA.asOf = Today /\ cB.asOf = Today)
         THEN /\ tC' = [asOf |-> Today, rows |-> cA.rows \cap cB.rows]
              /\ rC' = "ok"
         ELSE /\ rC' = "failed"
              /\ UNCHANGED tC
    /\ UNCHANGED <<inactive, logOk, tA, tB, cA, cB, dPc, dQueue, sent, rA, rB, rD>>

(***************************************************************************)
(* バッチ D：tC の会員に案内を送る（開始・1通ずつ送信・終了に分ける）       *)
(***************************************************************************)

\* 開始：送る相手の一覧を作る。
\*   naive        ：tC の行をそのまま使う
\*   snapshot・atomic：tC が今日のものでなければ失敗する。
\*                 今日のものなら、送信済みの人と対象外の人を除いた一覧を作る
\*                 （Lean 版の pending と同じ。確認はこの時点の1回だけ）
DStart(i) ==
    /\ dPc[i] = "idle"
    /\ IF Design = "naive"
         THEN /\ dQueue' = [dQueue EXCEPT ![i] = tC.rows]
              /\ dPc'    = [dPc EXCEPT ![i] = "sending"]
              /\ UNCHANGED rD
         ELSE IF tC.asOf = Today
                THEN /\ dQueue' = [dQueue EXCEPT ![i] =
                                     {u \in tC.rows : u \notin SentUsers /\ IsTarget(u)}]
                     /\ dPc'    = [dPc EXCEPT ![i] = "sending"]
                     /\ UNCHANGED rD
                ELSE /\ dPc' = [dPc EXCEPT ![i] = "done"]
                     /\ rD'  = "failed"
                     /\ UNCHANGED dQueue
    /\ UNCHANGED <<inactive, logOk, tA, tB, tC, cPc, cA, cB, sent, rA, rB, rC>>

\* 1通送る。送る順番は決まっていない（一覧のどれからでも送りうる）。
\*   atomic だけは、送るその瞬間に「送信済みでないか」「今も対象者か」を確かめ、
\*   当てはまれば送らずに飛ばす（配信基盤の重複防止キーと、送信直前の確認にあたる）
DSend(i, u) ==
    /\ dPc[i] = "sending"
    /\ u \in dQueue[i]
    /\ dQueue' = [dQueue EXCEPT ![i] = @ \ {u}]
    /\ IF Design = "atomic" /\ (u \in SentUsers \/ ~IsTarget(u))
         THEN UNCHANGED sent
         ELSE sent' = Append(sent, <<u, IsTarget(u)>>)
    /\ UNCHANGED <<inactive, logOk, tA, tB, tC, cPc, cA, cB, dPc, rA, rB, rC, rD>>

\* 一覧を送り終えたら、正常終了
DFinish(i) ==
    /\ dPc[i] = "sending"
    /\ dQueue[i] = {}
    /\ dPc' = [dPc EXCEPT ![i] = "done"]
    /\ rD'  = "ok"
    /\ UNCHANGED <<inactive, logOk, tA, tB, tC, cPc, cA, cB, dQueue, sent, rA, rB, rC>>

\* 送信の途中で異常終了する（記事のシナリオB・C）
DCrash(i) ==
    /\ dPc[i] = "sending"
    /\ dPc' = [dPc EXCEPT ![i] = "done"]
    /\ rD'  = "failed"
    /\ UNCHANGED <<inactive, logOk, tA, tB, tC, cPc, cA, cB, dQueue, sent, rA, rB, rC>>

(***************************************************************************)
(* 外乱                                                                    *)
(***************************************************************************)

\* 会員 u が利用を再開する（いつでも起きうる）
Use(u) ==
    /\ u \in inactive
    /\ inactive' = inactive \ {u}
    /\ UNCHANGED <<logOk, tA, tB, tC, cPc, cA, cB, dPc, dQueue, sent, rA, rB, rC, rD>>

\* 利用ログが壊れる（記事のシナリオD）
BreakSource ==
    /\ AllowSourceFault
    /\ logOk
    /\ logOk' = FALSE
    /\ UNCHANGED <<inactive, tA, tB, tC, cPc, cA, cB, dPc, dQueue, sent, rA, rB, rC, rD>>

(***************************************************************************)
(* 全体の動き：どの手順が、どの順番で起きてもよい                          *)
(* （スケジューラーは順序を保証しない。Lean 版の「任意の実行順」と同じ）   *)
(***************************************************************************)
Next ==
    \/ RunA \/ RunB
    \/ CReadA \/ CReadB \/ CWrite
    \/ \E i \in DInstances : DStart(i) \/ DFinish(i) \/ DCrash(i)
    \/ \E i \in DInstances, u \in Users : DSend(i, u)
    \/ \E u \in Users : Use(u)
    \/ BreakSource

Spec == Init /\ [][Next]_vars

(***************************************************************************)
(* 安全制約（Lean 版の sc1〜sc3 と同じ）                                   *)
(* TLC は、到達できるすべての状態で、これが成り立つかを調べる              *)
(***************************************************************************)

\* SC1（H1 の否定）：送った通知は、送った時点ですべて本当の対象者宛て
SC1 == \A i \in 1..Len(sent) : sent[i][2] = TRUE

\* SC2（H2 の否定）：同じ会員に重複して送っていない
SC2 == \A i, j \in 1..Len(sent) : i # j => sent[i][1] # sent[j][1]

\* SC3（H3 の否定）：全ジョブが正常終了したなら、対象者全員に送っている
AllOk == rA = "ok" /\ rB = "ok" /\ rC = "ok" /\ rD = "ok"
SC3 == AllOk => \A u \in Users : IsTarget(u) => u \in SentUsers

=============================================================================
