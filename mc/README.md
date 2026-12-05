# mc: model checking 用の Prolepsis 仕様

`../prolepsis.tla`(`define-prolepsis` の仕様)から、証明のためだけの変数を削った TLC 用の版である。
`../prolepsis.tla` は変えていない。TLC 用の変更はこのディレクトリの中だけにある。

## 削ったもの

- 履歴変数 `elections`、`allLogs`、`voterLog`
- メッセージの `mlog`(RequestVote 応答と AppendEntries 要求)
- log の entry の `canonicalized`
- それに伴う `Next` の `allLogs'` と `StartLeadership` の `elections'`

プロトコルの動作(`prolepsis.tla` の他の定義)は、そのままである。log の entry は `[term, value]` になる。

## 足したもの

- ghost 変数 `committed`(これまでにコミットされた最長の列)と `violated`(コミットされた接頭辞が、それと食い違ったことがあるか)。
  `McNext` が、各ステップで `commitIndex` の接頭辞から更新する。論文の State Machine Safety(時間をまたぐ形)はこれで検査する。
- 不変条件: `SMS`(`~violated`)、`SMSNow`(同時刻の一致)、`CommitBound`、`LeaderUnique`。
- 有限モデルの定義: `Bound`(term・log の長さ・メッセージ数・同じメッセージの個数の上限)、`TermSet`(`Term <- TermSet`)、`PCycle`(proleptor が順に回る)。
- Next の版: `McNext`(全部)、`McNextNoDup`(メッセージの複製なし)、`McNextNoFault`(Restart と、メッセージの複製・消失なし)。小さい版は大きい版の部分集合なので、反例が出れば元の仕様の反例になる。

## 使い方

```bash
# 例: 1 台のサーバーで、4 workers、ヒープ 8g
JAR=/path/to/tla2tools.jar ./run.sh full_T3_L2.cfg
# ランダム探索
JAR=/path/to/tla2tools.jar ./run.sh full_T4_L3_v2.cfg -simulate num=100000 -depth 200
```

`mkcfg.sh` で、別の上限の `.cfg` を作る。ログは `out/`、状態は `states/` に出る(どちらも `.gitignore`)。

## 負の対照(反例が出ることの確認)

`prolepsis_mc_relaxed.tla` は、`HandleAppendStageEntriesRequest` の受理条件を緩めた版である。
受け手が `Len(log[i]) = baseIndex` でなく、「`baseIndex` の位置の term が一致し、それより長くてもよい」で受理する。
これは安全でなく、TLC が `SMS` の違反を見つけるはずである。

```bash
MODULE=prolepsis_mc_relaxed JAR=/path/to/tla2tools.jar ./run.sh relaxed_T4_L2.cfg
```

見つからなければ、`mc/` の検査そのものか、上限(term 4、メッセージ 6 以上が要る)が足りない。

## 確認済み

`SANY` で 2 つの仕様が構文を通ること、`smoke.cfg` と `full_T3_L2.cfg` が(ランダム探索の数秒で)違反なく動くこと。
本格的な走査(上の `bfs`)と負の対照は、まだ走らせていない。
