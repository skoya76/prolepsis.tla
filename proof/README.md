# proof: State Machine Safety の TLAPS 証明

`../prolepsis.tla`(`define-prolepsis` の仕様)について、State Machine Safety を TLAPS で機械検査した証明である。
論文の手証明(`tex/proof-section`)と同じ構成で、補題の名前も対応している。

## 何が証明されているか

次の 2 つの定理が、`tlapm` で OMITTED なしに証明済みである(`tlaps/new/SLBridge.tla`)。

```tla
THEOREM FinalSMSNew == NUSpec => [](O!SMS)
THEOREM SMSSeparateTimesNew ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW x, NEW e1, NEW e2
  PROVE  NUSpec => ((<>Com(i, x, e1) /\ <>Com(j, x, e2)) => e1 = e2)
```

- `SMS`(同じ時刻):任意の 2 台 i, j と、`1 <= x <= min(commitIndex[i], commitIndex[j])` を満たす x について、`log[i][x] = log[j][x]`。
- `SMSSeparateTimes`(論文の形、時刻が別でもよい):x 番目がコミット済みになる時刻が i と j で異なっても、その値 e1, e2 は等しい。
  `Com(i, x, e)` は「`x <= commitIndex[i]` かつ `log[i][x] = e`」。
- `NUSpec` は、`../prolepsis.tla` の `Init /\ [][Next]` に、証明用の履歴変数の更新(`HNext`)を足したものである。
  履歴変数は仕様の動作を変えない(`Next` の各ステップの前後の状態から決まる)。

## 仮定

仮定は 5 つで、すべて「定数の型と区別」についてである。プロトコルの性質は仮定していない。

- `ServerAssm`:`Server` は有限で空でない。
- `NilAssm`:`Nil` は `Server` の要素でない。
- `MsgTypeAssm`、`MsgDistinct`:メッセージの種類を表す 8 つの定数は互いに異なる。
- `StateAssm`:サーバーの状態を表す 4 つの定数は互いに異なる。

## 構成

仕様は 2 つある。

- `../prolepsis.tla`:いまの仕様。stage entry を term ごとの列 `stageLog[i][u]` で持つ。
- `spec/prolepsisold.tla`:1 つ前の仕様。stage entry を集合 `stageEntries` で持つ。ほかは同じで、HandleAppendEntriesRequest の
  衝突の分岐で LET に入れていた関数式を、`tlapm` の INSTANCE の不具合を避けるため直接書いた(意味は同じ)。

証明は 2 段階である。

1. **旧チェーン**(`tlaps/Prolepsis*.tla`、52 モジュール)は、旧仕様について `FinalSMS` と `SMSSeparateTimes` を証明する。
   手証明の補題に対応し、`Facts`(数え上げ)→ `Election`・`Types`・`IT`(不変条件)→ … → `L1..L10`(Lemma 8)→ `H1..H8`(Lemma H)→ `Final`、`Sep` と進む。
2. **新チェーン**(`tlaps/new/`、15 モジュール)は、いまの仕様が旧仕様へ写像で refine することを示す。
   写像は、`stageEntries` を `stageLog` から作る集合に、メッセージの bag を要素ごとに変換した bag に置き換えるものである。
   `SLBridge.tla` が、旧チェーンの最終定理を INSTANCE で借りて、上の 2 定理を出す。

新しい仕様の側で証明しているのは、写像が動作を保つこと(`SLSim*`)と、stage 列の構造不変条件(`SLIT`、`SLExtra`)である。
旧チェーンは書き換えていない。

## 検査のしかた

`tlapm`(TLAPS 1.5 系)と、バックエンドの z3 が要る。1 モジュールずつ走らせる(並列に走らせると、一部の義務が時間切れになる)。

```bash
cd tlaps
TLAPM=/path/to/tlapm ./check-all.sh        # 全部。数時間かかる
TLAPM=/path/to/tlapm ./new/run.sh SLBridge # 最後の定理だけ(旧チェーンの中身は再検査しない)
```

結果の要約は `tlaps/logs/summary.txt` と `tlaps/logs-new/summary.txt` に出る(`.gitignore` 済み)。
`SLBridge` は約 7 分、義務は 86 個で、すべて通る。

## 義務の数(すべて証明済み)

新チェーン:SLFacts 163, SLElection 485, SLTypes 180, SLIT 2256, SLExtra 491, SLView 812, SLBag 313, SLSim0 230, SLSim1 157, SLSim2 216,
SLSim3 111, SLSim4 445, SLSim4b 84, SLSim5 307, SLBridge 86(合計 6336)。

旧チェーン:Facts 162, Election 485, Types 180, IT 936, Lao 654, Term 913, Stage 847, Mono 860, Base 499, Canon 530, HL 275, LM1 360, LM2 178, LM3 197,
LM4 334, LM5 534, LM6 116, LM7 230, C1 322, C2 275, C3 408, C4 533, C5 877, C6 0, D1 533, D2 191, GF 0, GFa 335, GFb 837, GFc 1056, GFd 49, GFe 70,
L1 238, L2 171, L3 229, L4 167, L5 235, L6 21, L7 234, L8 203, L9 551, L10 81, H1 315, H2 711, H3 236, H4 124, H5 403, H6 408, H7 274, H8 69, Final 36, Sep 157。

## 注意

- 仕様 `../prolepsis.tla` には、証明のためだけの変数(`elections`、`allLogs`、`voterLog`、メッセージの `mlog`、log の entry の `canonicalized`)が残っている。
  証明がこれらを使うからである。model checking 用に削った版は、`model-check` ブランチの `mc/` にある。
- `canonicalized` はどの動作も読まない。log の新しさの比較には使わない。
