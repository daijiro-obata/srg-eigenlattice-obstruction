# 固有格子の mod 4 判別式障害 — Lean 4 検証パッケージ

Brouwer のパラメータ表（v ≤ 1300）のうち **37 パラメータ集合**の非存在を形式化したもの。
未解決 35 件と、既知非存在の独立な再導出 2 件からなる。

## 最終定理（純 Mathlib 語彙）

```lean
theorem SRGObstruction.no_srg_mod4_table {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ¬ G.IsSRGWith 154 51 8 21 ∧
    ¬ G.IsSRGWith 169 42 5 12 ∧
    ⋯                                    -- 37 個の連言
    ¬ G.IsSRGWith 1248 203 22 35
```

個別の定理は `no_srg_{v}_{k}_{λ}_{μ}`（グラフ版、37 個）と
`no_srglike_{v}_{k}_{λ}_{μ}`（行列版、37 個）。
行列版は `SRGLike`（対称・対角零・SRG の二次恒等式）しか仮定せず、
**0/1 成分を仮定しない**ぶん主張が強い。

依存公理はいずれも `[propext, Classical.choice, Quot.sound]` のみ。

## 環境の固定

| | |
|---|---|
| Mathlib コミット | `64fbe722961f672fe20c1b43539821feedd1f36d` |
| toolchain | `leanprover/lean4:v4.34.0-rc2` |

`lake-manifest.json` と `lean-toolchain` をリポジトリに含めてあるので、
この二つが再現性を担保する。

## ファイルと依存順

| # | ファイル | 内容 |
|---|---|---|
| 1 | `L6_EvenDet.lean` | 補題 4′: ZMod 4 Schur ピボット（det ≡ (−1)^{n/2} mod 4） |
| 2 | `SRG_Core.lean` | SRGLike 定義、L0 スペクトル恒等式、L3 偶性、L5 直交スタック |
| 3 | `SRG_ModP.lean` | 補題 2′(L4): mod p 単射 ⟹ p∤det、N 行列トリック |
| 4 | `SRG_KernelBasis.lean` | L2: 整数核の基底行列（PID） |
| 5 | `SRG_Spectra.lean` | 固有直交性・k 核退化・Lagrange 三点恒等式 |
| 6 | `SRG_Count.lean` | L1 上界（独立性）＋ Lagrange 分解 |
| 7 | `SRG_CountQ.lean` | L1 下界（ℚ-span） |
| 8 | `SRG_Trace.lean` | L1 トレース恒等式（共役 + tr） |
| 9 | `SRG_PosDet.lean` | 正定値 ⟹ det > 0（ℚ、Schur 帰納） |
| 10 | `SRG_Mod4Arith.lean` | 素因数分解 mod 4、ふるい定理（`branchS`） |
| 11 | `SRG_Glue.lean` | 糊: shift、Gram 非零/正値の応用形、重複度ピン留め |
| 12 | `SRG_Main.lean` | **`branchD_core`**: 一般障害定理（算術条件 ⟹ False） |
| 13 | `SRG_InstanceLemmas.lean` | (P8) を r−s の条件に還元する補助補題 2 本 |
| 14 | `SRG_Instances.lean` | **行列版 37 インスタンス**（機械生成） |
| 15 | `SRG_Bridge.lean` | IsSRGWith → SRGLike 橋渡し |
| 16 | `SRG_All.lean` | **グラフ版 37 定理**と `no_srg_mod4_table` |
| 17 | `SRG_Sanity.lean` | 陽性対照（SRGLike / IsSRGWith の非空虚性） |
| 18 | `SRGAll.lean` | ルート（上記を import するだけ） |

依存順は Lake が解決するので、手で olean 化する必要はない。

## 検証手順

```bash
lake exe cache get     # Mathlib のビルド済み olean を取得（初回のみ、10〜20 分）
lake build             # 自前の 18 ファイルのみコンパイル（数分）
```

### 監査（これが全て）

```bash
# 1. 穴がないこと
grep -rn "sorry\|admit\b" src/*.lean
grep -rn "native_decide\|implemented_by\|extern\|unsafe" src/

# 2. 依存公理が標準 3 つのみであること
sh scripts/gen_check_axioms.sh
```

`gen_check_axioms.sh` は `src/` から公開定理名を抽出して
`scripts/check_axioms.lean` を生成し、実行する。
全 37 件 ＋ `no_srg_mod4_table` が

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

を返すことを確認する。異常だけを見たい場合は

```bash
sh scripts/gen_check_axioms.sh | grep -v "propext, Classical.choice, Quot.sound"
```

（何も出なければ全件クリーン）

## 監査面（信頼すべきもの）

読む必要があるのは次の 3 点のみ。

1. `no_srg_mod4_table` の定理文（`src/SRG_All.lean` の末尾）
2. Mathlib の `SimpleGraph.IsSRGWith` の定義
3. `#print axioms` の出力

中間定義（`SRGLike`、`branchS` など）はカーネルが含意鎖を検証するため、
信頼対象ではない。

`SRG_Sanity.lean` は、入口の述語である `SRGLike` と Mathlib の `IsSRGWith`
それぞれにモデルがあること（＝定義が空虚でないこと）を確認する陽性対照である。
`branchD_core` の仮定一式に対する witness ではない。あの定理は仮定一式から
`False` を導くものなので、仮定一式にモデルがあってはならない。

## θ の奇性について

`branchD_core` は `hrodd : Odd r` を仮定し、`eigvec_norm_even` で
Λ_r の偶性を出している（xᵀAx = r‖x‖² が偶、r が奇ゆえ ‖x‖² が偶）。

偶性は r の奇性を仮定しなくても出る：θ ≠ k なら Λ_θ ⊆ **1**^⊥ なので
∑xᵢ = 0、したがって ‖x‖² = ∑xᵢ² ≡ ∑xᵢ = 0 (mod 2)。
直交性は `SRG_Spectra.lean` の `col_sum_zero` として既にある。

ただし現在コミットされている `branchD_core` は簡易な経路を採っており、
`hrodd` を落とすと型が変わって 37 インスタンス全部に波及する。
一般化は将来課題。37 件はいずれも `hrodd` を満たすので、
現状の適用範囲には影響しない。

## インスタンスの生成

`src/SRG_Instances.lean` は `scripts/gen37.py` の出力である
（データは `data/inst_data.json`）。テンプレートは 630 のものと同一で、
パラメータごとに変わるのは次の 4 点のみ。

- `branchD_core` に渡す `r, s, f, g` と `Odd` の証人
- (P8): `|r−s| = q^a`（q ≡ 1 mod 4）を `no3_dvd_of_primePow` に渡す
- `c₁` の素因数分解の連鎖（`primeFactors_mul` は素因数の総数 − 1 回、
  `Prime.primeFactors` は**相異なる**素数の個数だけ。`rw` が同一パターンを
  一括置換するため）
- `v` の素因数分解と `branchS` の値

テンプレートを直したら

```bash
python3 scripts/gen37.py data/inst_data.json > src/SRG_Instances.lean
```

で 37 件に一括反映される。

## 補グラフの扱い

37 件のうち 8 件は、Brouwer 表の原グラフ側では (P4)(P5) を同時に満たす θ が
存在せず、**補グラフ側で発火する**。補グラフの固有値は −1−s, −1−r なので
パリティ構造が変わるためである。

行列版はその 8 件について補グラフのパラメータで定理を立てており、
グラフ版では Mathlib の `SimpleGraph.IsSRGWith.compl` を経由して
表に載っている原グラフ側の主張に落としている。
グラフが存在すれば補グラフも存在するので、表の両方の行が同時に埋まる。

## 残作業

- `ParamFire` decidable 述語による一般定理の decide 化（任意）
- CI（sorry 検出 + `#print axioms` 検査の自動化）
- 2 進の局所理論による拡張（本リポジトリの範囲外。将来課題）
