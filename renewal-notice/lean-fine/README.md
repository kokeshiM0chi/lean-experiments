# 第3段階：TLA+ が見つけた経路を取り込んだ Lean のモデル

第1段階の Lean のモデル（`../lean/`）はそのまま残し、TLA+（`../tla/`）と同じ細かさで書き直したモデルを、
このディレクトリに独立した Lean プロジェクトとして置いている。解説は [../docs/12-lean-fine.md](../docs/12-lean-fine.md)。

| 段階 | ディレクトリ | バッチのモデル | 分かったこと |
|---|---|---|---|
| 1 | `../lean/` | バッチ1回が1ステップ（途中で割り込まれない） | 対策なし版のハザード候補がビルドエラーとして見つかる。対策版の SC1 は証明できる |
| 2 | `../tla/` | C・D を細かい手順に分け、D の同時実行2つ | 対策版でも、D の最中の割り込みで SC1・SC2 が破れる |
| 3 | `./`（ここ） | TLA+ と同じ細かさ。D の同時実行と会員の数に上限なし | 対策版の失敗を Lean でも確かめ、直した設計の SC1・SC2 を上限なしに証明する |

## ファイル

| ファイル | 内容 |
|---|---|
| `RenewalNoticeFine/Model.lean` | 細かいモデル。C を3手順、D を「開始・1通送る・終了・異常終了」に分ける。設計は `naive` / `snapshot` / `atomic` |
| `RenewalNoticeFine/Safety.lean` | 安全制約 SC1〜SC3（第1段階と同じ内容） |
| `RenewalNoticeFine/Steps.lean` | どの設計でも、送信記録が変わるのは `dSend` の1通だけ、という補題 |
| `RenewalNoticeFine/Counterexamples.lean` | TLA+ の反例を `decide` で再生する。直した設計では同じ実行順でも破れない |
| `RenewalNoticeFine/AtomicSafe.lean` | 直した設計（`atomic`）の SC1・SC2 を、どんな実行順でも成り立つと証明する |
| `Detect/Snapshot.lean` | 対策版（`snapshot`）の安全制約を定理として書く。`dSend` の箇所でビルドが失敗する |

## 動かし方

```sh
lake build                  # 証明と反例の再生。成功する
lake build DetectSnapshot   # 対策版の安全制約。失敗し、ハザード候補が出る
```

依存ライブラリはない（Lean 本体だけ）。Lean のバージョンは第1段階と同じ `v4.36.0`。
