/-
Graph-level statements in pure Mathlib vocabulary.

GENERATED -- do not edit by hand.

NOTE: the 8 complement cases go through Mathlib's `SimpleGraph.IsSRGWith.compl`:
  IsSRGWith.compl : G.IsSRGWith n k l mu -> Gᶜ.IsSRGWith n (n-k-1) (n-(2*k-mu)-2) (n-(2*k-l))
These are the least-tested part of this file; if `norm_num at hc` does not
produce the expected numerals, adjust that line only.
-/
import SRG_Bridge
import SRG_Instances

open Matrix SimpleGraph

namespace SRGObstruction


/-- (154,51,8,21); ruled out via its complement (154,102,71,60). -/
theorem no_srg_154_51_8_21 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 154 51 8 21 := by
  classical
  intro hG
  have e : V ≃ Fin 154 := Fintype.equivFinOfCardEq hG.card
  have hc : Gᶜ.IsSRGWith 154 102 71 60 := by
    have := hG.compl
    norm_num at this
    exact this
  exact no_srglike_154_102_71_60 _ (isSRGWith_SRGLike Gᶜ hc e)

/-- (169,42,5,12) -/
theorem no_srg_169_42_5_12 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 169 42 5 12 := by
  classical
  intro hG
  have e : V ≃ Fin 169 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_169_42_5_12 _ (isSRGWith_SRGLike G hG e)

/-- (169,70,27,30) -/
theorem no_srg_169_70_27_30 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 169 70 27 30 := by
  classical
  intro hG
  have e : V ≃ Fin 169 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_169_70_27_30 _ (isSRGWith_SRGLike G hG e)

/-- (209,52,15,12) -/
theorem no_srg_209_52_15_12 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 209 52 15 12 := by
  classical
  intro hG
  have e : V ≃ Fin 209 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_209_52_15_12 _ (isSRGWith_SRGLike G hG e)

/-- (235,52,9,12) -/
theorem no_srg_235_52_9_12 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 235 52 9 12 := by
  classical
  intro hG
  have e : V ≃ Fin 235 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_235_52_9_12 _ (isSRGWith_SRGLike G hG e)

/-- (289,54,1,12) -/
theorem no_srg_289_54_1_12 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 289 54 1 12 := by
  classical
  intro hG
  have e : V ≃ Fin 289 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_289_54_1_12 _ (isSRGWith_SRGLike G hG e)

/-- (289,90,23,30) -/
theorem no_srg_289_90_23_30 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 289 90 23 30 := by
  classical
  intro hG
  have e : V ≃ Fin 289 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_289_90_23_30 _ (isSRGWith_SRGLike G hG e)

/-- (289,126,53,56) -/
theorem no_srg_289_126_53_56 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 289 126 53 56 := by
  classical
  intro hG
  have e : V ≃ Fin 289 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_289_126_53_56 _ (isSRGWith_SRGLike G hG e)

/-- (375,154,53,70) -/
theorem no_srg_375_154_53_70 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 375 154 53 70 := by
  classical
  intro hG
  have e : V ≃ Fin 375 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_375_154_53_70 _ (isSRGWith_SRGLike G hG e)

/-- (375,170,85,70) -/
theorem no_srg_375_170_85_70 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 375 170 85 70 := by
  classical
  intro hG
  have e : V ≃ Fin 375 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_375_170_85_70 _ (isSRGWith_SRGLike G hG e)

/-- (391,140,39,56) -/
theorem no_srg_391_140_39_56 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 391 140 39 56 := by
  classical
  intro hG
  have e : V ≃ Fin 391 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_391_140_39_56 _ (isSRGWith_SRGLike G hG e)

/-- (430,39,8,3); ruled out via its complement (430,390,353,360). -/
theorem no_srg_430_39_8_3 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 430 39 8 3 := by
  classical
  intro hG
  have e : V ≃ Fin 430 := Fintype.equivFinOfCardEq hG.card
  have hc : Gᶜ.IsSRGWith 430 390 353 360 := by
    have := hG.compl
    norm_num at this
    exact this
  exact no_srglike_430_390_353_360 _ (isSRGWith_SRGLike Gᶜ hc e)

/-- (441,190,89,76) -/
theorem no_srg_441_190_89_76 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 441 190 89 76 := by
  classical
  intro hG
  have e : V ≃ Fin 441 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_441_190_89_76 _ (isSRGWith_SRGLike G hG e)

/-- (494,85,12,15); ruled out via its complement (494,408,337,336). -/
theorem no_srg_494_85_12_15 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 494 85 12 15 := by
  classical
  intro hG
  have e : V ≃ Fin 494 := Fintype.equivFinOfCardEq hG.card
  have hc : Gᶜ.IsSRGWith 494 408 337 336 := by
    have := hG.compl
    norm_num at this
    exact this
  exact no_srglike_494_408_337_336 _ (isSRGWith_SRGLike Gᶜ hc e)

/-- (507,44,1,4) -/
theorem no_srg_507_44_1_4 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 507 44 1 4 := by
  classical
  intro hG
  have e : V ≃ Fin 507 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_507_44_1_4 _ (isSRGWith_SRGLike G hG e)

/-- (616,205,90,57); ruled out via its complement (616,410,261,296). -/
theorem no_srg_616_205_90_57 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 616 205 90 57 := by
  classical
  intro hG
  have e : V ≃ Fin 616 := Fintype.equivFinOfCardEq hG.card
  have hc : Gᶜ.IsSRGWith 616 410 261 296 := by
    have := hG.compl
    norm_num at this
    exact this
  exact no_srglike_616_410_261_296 _ (isSRGWith_SRGLike Gᶜ hc e)

/-- (625,130,15,30) -/
theorem no_srg_625_130_15_30 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 625 130 15 30 := by
  classical
  intro hG
  have e : V ≃ Fin 625 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_625_130_15_30 _ (isSRGWith_SRGLike G hG e)

/-- (625,182,45,56) -/
theorem no_srg_625_182_45_56 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 625 182 45 56 := by
  classical
  intro hG
  have e : V ≃ Fin 625 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_625_182_45_56 _ (isSRGWith_SRGLike G hG e)

/-- (625,234,83,90) -/
theorem no_srg_625_234_83_90 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 625 234 83 90 := by
  classical
  intro hG
  have e : V ≃ Fin 625 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_625_234_83_90 _ (isSRGWith_SRGLike G hG e)

/-- (625,286,129,132) -/
theorem no_srg_625_286_129_132 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 625 286 129 132 := by
  classical
  intro hG
  have e : V ≃ Fin 625 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_625_286_129_132 _ (isSRGWith_SRGLike G hG e)

/-- (630,68,1,8) -/
theorem no_srg_630_68_1_8 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 630 68 1 8 := by
  classical
  intro hG
  have e : V ≃ Fin 630 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_630_68_1_8 _ (isSRGWith_SRGLike G hG e)

/-- (690,318,121,168) -/
theorem no_srg_690_318_121_168 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 690 318 121 168 := by
  classical
  intro hG
  have e : V ≃ Fin 690 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_690_318_121_168 _ (isSRGWith_SRGLike G hG e)

/-- (721,220,69,66) -/
theorem no_srg_721_220_69_66 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 721 220 69 66 := by
  classical
  intro hG
  have e : V ≃ Fin 721 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_721_220_69_66 _ (isSRGWith_SRGLike G hG e)

/-- (750,210,55,60) -/
theorem no_srg_750_210_55_60 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 750 210 55 60 := by
  classical
  intro hG
  have e : V ≃ Fin 750 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_750_210_55_60 _ (isSRGWith_SRGLike G hG e)

/-- (750,214,63,60) -/
theorem no_srg_750_214_63_60 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 750 214 63 60 := by
  classical
  intro hG
  have e : V ≃ Fin 750 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_750_214_63_60 _ (isSRGWith_SRGLike G hG e)

/-- (780,369,158,189); ruled out via its complement (780,410,229,200). -/
theorem no_srg_780_369_158_189 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 780 369 158 189 := by
  classical
  intro hG
  have e : V ≃ Fin 780 := Fintype.equivFinOfCardEq hG.card
  have hc : Gᶜ.IsSRGWith 780 410 229 200 := by
    have := hG.compl
    norm_num at this
    exact this
  exact no_srglike_780_410_229_200 _ (isSRGWith_SRGLike Gᶜ hc e)

/-- (841,150,11,30) -/
theorem no_srg_841_150_11_30 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 841 150 11 30 := by
  classical
  intro hG
  have e : V ≃ Fin 841 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_841_150_11_30 _ (isSRGWith_SRGLike G hG e)

/-- (841,210,41,56) -/
theorem no_srg_841_210_41_56 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 841 210 41 56 := by
  classical
  intro hG
  have e : V ≃ Fin 841 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_841_210_41_56 _ (isSRGWith_SRGLike G hG e)

/-- (841,270,79,90) -/
theorem no_srg_841_270_79_90 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 841 270 79 90 := by
  classical
  intro hG
  have e : V ≃ Fin 841 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_841_270_79_90 _ (isSRGWith_SRGLike G hG e)

/-- (841,330,125,132) -/
theorem no_srg_841_330_125_132 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 841 330 125 132 := by
  classical
  intro hG
  have e : V ≃ Fin 841 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_841_330_125_132 _ (isSRGWith_SRGLike G hG e)

/-- (841,390,179,182) -/
theorem no_srg_841_390_179_182 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 841 390 179 182 := by
  classical
  intro hG
  have e : V ≃ Fin 841 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_841_390_179_182 _ (isSRGWith_SRGLike G hG e)

/-- (871,348,137,140) -/
theorem no_srg_871_348_137_140 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 871 348 137 140 := by
  classical
  intro hG
  have e : V ≃ Fin 871 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_871_348_137_140 _ (isSRGWith_SRGLike G hG e)

/-- (875,184,33,40) -/
theorem no_srg_875_184_33_40 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 875 184 33 40 := by
  classical
  intro hG
  have e : V ≃ Fin 875 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_875_184_33_40 _ (isSRGWith_SRGLike G hG e)

/-- (931,180,29,36) -/
theorem no_srg_931_180_29_36 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 931 180 29 36 := by
  classical
  intro hG
  have e : V ≃ Fin 931 := Fintype.equivFinOfCardEq hG.card
  exact no_srglike_931_180_29_36 _ (isSRGWith_SRGLike G hG e)

/-- (1026,451,212,187); ruled out via its complement (1026,574,309,336). -/
theorem no_srg_1026_451_212_187 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 1026 451 212 187 := by
  classical
  intro hG
  have e : V ≃ Fin 1026 := Fintype.equivFinOfCardEq hG.card
  have hc : Gᶜ.IsSRGWith 1026 574 309 336 := by
    have := hG.compl
    norm_num at this
    exact this
  exact no_srglike_1026_574_309_336 _ (isSRGWith_SRGLike Gᶜ hc e)

/-- (1148,481,210,195); ruled out via its complement (1148,666,379,396). -/
theorem no_srg_1148_481_210_195 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 1148 481 210 195 := by
  classical
  intro hG
  have e : V ≃ Fin 1148 := Fintype.equivFinOfCardEq hG.card
  have hc : Gᶜ.IsSRGWith 1148 666 379 396 := by
    have := hG.compl
    norm_num at this
    exact this
  exact no_srglike_1148_666_379_396 _ (isSRGWith_SRGLike Gᶜ hc e)

/-- (1248,203,22,35); ruled out via its complement (1248,1044,875,864). -/
theorem no_srg_1248_203_22_35 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ G.IsSRGWith 1248 203 22 35 := by
  classical
  intro hG
  have e : V ≃ Fin 1248 := Fintype.equivFinOfCardEq hG.card
  have hc : Gᶜ.IsSRGWith 1248 1044 875 864 := by
    have := hG.compl
    norm_num at this
    exact this
  exact no_srglike_1248_1044_875_864 _ (isSRGWith_SRGLike Gᶜ hc e)


/-! ### All 37 parameter sets in one statement -/

/-- No strongly regular graph exists with any of these parameter sets.
Two of them, (154,51,8,21) and (289,54,1,12), were already known not to exist and are
re-derived here independently; the remaining 35 were open in Brouwer's table. -/
theorem no_srg_mod4_table {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ¬ G.IsSRGWith 154 51 8 21 ∧
    ¬ G.IsSRGWith 169 42 5 12 ∧
    ¬ G.IsSRGWith 169 70 27 30 ∧
    ¬ G.IsSRGWith 209 52 15 12 ∧
    ¬ G.IsSRGWith 235 52 9 12 ∧
    ¬ G.IsSRGWith 289 54 1 12 ∧
    ¬ G.IsSRGWith 289 90 23 30 ∧
    ¬ G.IsSRGWith 289 126 53 56 ∧
    ¬ G.IsSRGWith 375 154 53 70 ∧
    ¬ G.IsSRGWith 375 170 85 70 ∧
    ¬ G.IsSRGWith 391 140 39 56 ∧
    ¬ G.IsSRGWith 430 39 8 3 ∧
    ¬ G.IsSRGWith 441 190 89 76 ∧
    ¬ G.IsSRGWith 494 85 12 15 ∧
    ¬ G.IsSRGWith 507 44 1 4 ∧
    ¬ G.IsSRGWith 616 205 90 57 ∧
    ¬ G.IsSRGWith 625 130 15 30 ∧
    ¬ G.IsSRGWith 625 182 45 56 ∧
    ¬ G.IsSRGWith 625 234 83 90 ∧
    ¬ G.IsSRGWith 625 286 129 132 ∧
    ¬ G.IsSRGWith 630 68 1 8 ∧
    ¬ G.IsSRGWith 690 318 121 168 ∧
    ¬ G.IsSRGWith 721 220 69 66 ∧
    ¬ G.IsSRGWith 750 210 55 60 ∧
    ¬ G.IsSRGWith 750 214 63 60 ∧
    ¬ G.IsSRGWith 780 369 158 189 ∧
    ¬ G.IsSRGWith 841 150 11 30 ∧
    ¬ G.IsSRGWith 841 210 41 56 ∧
    ¬ G.IsSRGWith 841 270 79 90 ∧
    ¬ G.IsSRGWith 841 330 125 132 ∧
    ¬ G.IsSRGWith 841 390 179 182 ∧
    ¬ G.IsSRGWith 871 348 137 140 ∧
    ¬ G.IsSRGWith 875 184 33 40 ∧
    ¬ G.IsSRGWith 931 180 29 36 ∧
    ¬ G.IsSRGWith 1026 451 212 187 ∧
    ¬ G.IsSRGWith 1148 481 210 195 ∧
    ¬ G.IsSRGWith 1248 203 22 35 :=
  ⟨no_srg_154_51_8_21 G,
   no_srg_169_42_5_12 G,
   no_srg_169_70_27_30 G,
   no_srg_209_52_15_12 G,
   no_srg_235_52_9_12 G,
   no_srg_289_54_1_12 G,
   no_srg_289_90_23_30 G,
   no_srg_289_126_53_56 G,
   no_srg_375_154_53_70 G,
   no_srg_375_170_85_70 G,
   no_srg_391_140_39_56 G,
   no_srg_430_39_8_3 G,
   no_srg_441_190_89_76 G,
   no_srg_494_85_12_15 G,
   no_srg_507_44_1_4 G,
   no_srg_616_205_90_57 G,
   no_srg_625_130_15_30 G,
   no_srg_625_182_45_56 G,
   no_srg_625_234_83_90 G,
   no_srg_625_286_129_132 G,
   no_srg_630_68_1_8 G,
   no_srg_690_318_121_168 G,
   no_srg_721_220_69_66 G,
   no_srg_750_210_55_60 G,
   no_srg_750_214_63_60 G,
   no_srg_780_369_158_189 G,
   no_srg_841_150_11_30 G,
   no_srg_841_210_41_56 G,
   no_srg_841_270_79_90 G,
   no_srg_841_330_125_132 G,
   no_srg_841_390_179_182 G,
   no_srg_871_348_137_140 G,
   no_srg_875_184_33_40 G,
   no_srg_931_180_29_36 G,
   no_srg_1026_451_212_187 G,
   no_srg_1148_481_210_195 G,
   no_srg_1248_203_22_35 G⟩

end SRGObstruction
