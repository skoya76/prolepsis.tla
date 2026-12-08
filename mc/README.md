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
- 有限モデルの定義: `Bound`(term・log の長さ・メッセージ数・同じメッセージの個数の上限)、`TermSet`(`Term <- TermSet`)、`PCycle`(proleptor が順に回る。台数に依らない)。
- Next の版: `McNext`(全部)、`McNextNoDup`(メッセージの複製なし)、`McNextNoFault`(Restart と、メッセージの複製・消失なし)。小さい版は大きい版の部分集合なので、反例が出れば元の仕様の反例になる。

## 使い方

```bash
# 例: 1 台のサーバーで、4 workers、ヒープ 8g
JAR=/path/to/tla2tools.jar ./run.sh full_T3_L2.cfg
# ランダム探索
JAR=/path/to/tla2tools.jar ./run.sh full_T4_L3_v2.cfg -simulate num=100000 -depth 200
```

`mkcfg.sh` で、別の上限の `.cfg` を作る。最後の引数にサーバー数を渡せる(省略で 3)。5 台用に `smoke5.cfg` と `nofault_T2_L1_n5.cfg`(上限は最小)を置いてある。n-1 の準過半数が過半数と異なるのは 5 台からなので、fast path の検査には 5 台が要る。ログは `out/`、状態は `states/` に出る(どちらも `.gitignore`)。

## 確認済み

`SANY` で 2 つの仕様が構文を通ること、`smoke.cfg` と `full_T3_L2.cfg` が(ランダム探索の数秒で)違反なく動くこと。
`smoke5.cfg` も、ランダム探索の数秒で違反なく動く。本格的な走査は、まだ走らせていない。
