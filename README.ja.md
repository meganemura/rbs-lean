# rbs-lean

rbs-lean は、Ruby の RBS 型を検査する Lean 4 製のツールです。
あるレコード型を別のレコード型の代わりに使える条件を証明し、使えない場合は反例を示します。
読み取り専用レコードの検査では、両方の型が同じキー集合を持つことを前提とし、キーがない場合と値が `nil` の場合を区別します。

## ビルドと実行

リポジトリのルートで Lean 4.24.0 と Lake を使って実行します。
検査器に外部依存はありません。

```sh
lake build
echo '{"id":"example","source":{"required":false,"nullable":true},"target":{"required":true,"nullable":false}}' | .lake/build/bin/rbs-check
```

この問い合わせでは、代入元が許す空のレコード `{}` を代入先は受け入れません。
応答にその反例が含まれます。

```json
{"id":"example","ok":false,"failed":["missing_key","nil_value"],"witness":{}}
```

## 検査を再現する

Lean と Ruby を用意し、リポジトリのルートで `./script/check_core.sh` を実行すると、証明の監査と CLI のテストが走ります。
外部の検査器を使った再現手順には、[比較実験](docs/checker-comparison/README.ja.md#検査器の比較結果を再現する)を参照してください。

## 詳細資料

- [レコード型とスカラー型の検査](docs/records/README.ja.md)
- [Steep・Scarp・RBS::Test との比較](docs/checker-comparison/README.ja.md)
- [読み取りメソッドの型と enum の値](docs/reader-contracts/README.ja.md)
- [引数の対応付けとメソッドの型](docs/method-contracts/README.ja.md)
- [Ruby と RBS のソースを使った実験](docs/source-experiments/README.ja.md)
- [変更と評価順](docs/mutation/README.ja.md)

[計画](PLAN.md)と[実験記録](EXPERIMENTS.md)には、各検証の前提と結果を記録しています。

## ライセンス

[MIT](LICENSE)
