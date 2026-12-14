import Target

open Set Filter Topology
open Finset (range range_mono)
open scoped BigOperators

private noncomputable def QGamma.prodRange (q a : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ range n, (1 - a * q ^ k)

private noncomputable def QGamma.prodLimit (q a : ℝ) : ℝ :=
  ∏' k : ℕ, (1 - a * q ^ k)

private theorem QGamma.factor_pos {q a : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : 0 ≤ a) (ha' : a < 1) (k : ℕ) : 0 < 1 - a * q ^ k := by
  have hp : q ^ k ≤ 1 := pow_le_one₀ hq hq'
  have h : a * q ^ k ≤ a := by simpa using mul_le_mul_of_nonneg_left hp ha
  linarith

private theorem QGamma.prodRange_pos {q a : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : 0 ≤ a) (ha' : a < 1) (n : ℕ) : 0 < QGamma.prodRange q a n :=
  Finset.prod_pos fun k _ => QGamma.factor_pos hq hq' ha ha' k

private theorem QGamma.prodLimit_spec {q a : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (ha : 0 ≤ a) (ha' : a < 1) :
    HasProd (fun k : ℕ => 1 - a * q ^ k) (QGamma.prodLimit q a) ∧ 0 < QGamma.prodLimit q a := by
  have hsum : Summable (fun k : ℕ => -(a * q ^ k)) :=
    ((summable_geometric_of_lt_one hq hq').mul_left a).neg
  have hlog : Summable (fun k : ℕ => Real.log (1 - a * q ^ k)) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hsum
  have hp := Real.hasProd_of_hasSum_log (QGamma.factor_pos hq hq'.le ha ha') hlog.hasSum
  refine ⟨hp.multipliable.hasProd, ?_⟩
  unfold QGamma.prodLimit
  rw [hp.tprod_eq]
  exact Real.exp_pos _

private theorem QGamma.prodLimit_le_prodRange {q a : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (ha : 0 ≤ a) (ha' : a < 1) (n : ℕ) :
    QGamma.prodLimit q a ≤ QGamma.prodRange q a n := by
  have hp := (QGamma.prodLimit_spec hq hq' ha ha').1
  apply le_of_tendsto hp.tendsto_prod_nat
  filter_upwards [eventually_ge_atTop n] with m hm
  apply Finset.prod_le_prod_of_subset_of_le_one₀ (range_mono hm)
  · intro k hk
    exact (QGamma.factor_pos hq hq'.le ha ha' k).le
  · intro k hk _
    exact sub_le_self _ (mul_nonneg ha (pow_nonneg hq _))

private noncomputable def QGamma.coeff (q : ℝ) (n : ℕ) : ℝ :=
  (QGamma.prodRange q q n)⁻¹

private theorem QGamma.coeff_pos {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    0 < QGamma.coeff q n := inv_pos.mpr (QGamma.prodRange_pos hq hq'.le hq hq' n)

private theorem QGamma.coeff_le {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    QGamma.coeff q n ≤ (QGamma.prodLimit q q)⁻¹ :=
  inv_anti₀ (QGamma.prodLimit_spec hq hq' hq hq').2
    (QGamma.prodLimit_le_prodRange hq hq' hq hq' n)

private theorem QGamma.coeff_step {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    QGamma.coeff q (n + 1) - QGamma.coeff q n = q ^ (n + 1) * QGamma.coeff q (n + 1) := by
  have hp := (QGamma.prodRange_pos hq hq'.le hq hq' n).ne'
  have hf := (QGamma.factor_pos hq hq'.le hq hq' n).ne'
  unfold QGamma.coeff
  rw [show QGamma.prodRange q q (n + 1) =
    QGamma.prodRange q q n * (1 - q * q ^ n) from Finset.prod_range_succ _ _]
  rw [pow_succ']
  field_simp
  ring

private theorem QGamma.series_summable {q a : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (ha : 0 ≤ a)
    (ha' : a < 1) : Summable (fun n : ℕ => QGamma.coeff q n * a ^ n) := by
  refine ((summable_geometric_of_lt_one ha ha').mul_left (QGamma.prodLimit q q)⁻¹).of_nonneg_of_le
    (fun n => mul_nonneg (QGamma.coeff_pos hq hq' n).le (pow_nonneg ha n)) ?_
  exact fun n => mul_le_mul_of_nonneg_right (QGamma.coeff_le hq hq' n) (pow_nonneg ha n)

private noncomputable def QGamma.series (q a : ℝ) : ℝ :=
  ∑' n : ℕ, QGamma.coeff q n * a ^ n

private theorem QGamma.series_step {q a : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (ha : 0 ≤ a)
    (ha' : a < 1) : (1 - a) * QGamma.series q a = QGamma.series q (a * q) := by
  have haq : 0 ≤ a * q := mul_nonneg ha hq
  have haq' : a * q < 1 :=
    (show a * q ≤ a by simpa using mul_le_mul_of_nonneg_left hq'.le ha).trans_lt ha'
  have h := QGamma.series_summable hq hq' ha ha'
  have ht := QGamma.series_summable hq hq' haq haq'
  have hzero : QGamma.coeff q 0 = 1 := by simp [QGamma.coeff, QGamma.prodRange]
  have hterm (n : ℕ) :
      QGamma.coeff q (n + 1) * a ^ (n + 1) =
        QGamma.coeff q (n + 1) * (a * q) ^ (n + 1) + a * (QGamma.coeff q n * a ^ n) := by
    rw [mul_pow, show a * (QGamma.coeff q n * a ^ n) = QGamma.coeff q n * a ^ (n + 1) by
      rw [pow_succ]; ring]
    linear_combination a ^ (n + 1) * QGamma.coeff_step hq hq' n
  have ht' : Summable (fun n : ℕ => QGamma.coeff q (n + 1) * (a * q) ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr ht
  have hdecomp : QGamma.series q a = QGamma.series q (a * q) + a * QGamma.series q a := by
    unfold QGamma.series
    calc
      _ = 1 + ∑' n : ℕ, QGamma.coeff q (n + 1) * a ^ (n + 1) := by
        simpa only [Finset.sum_range_one, pow_zero, mul_one, hzero] using (h.sum_add_tsum_nat_add 1).symm
      _ = 1 + (∑' n : ℕ, QGamma.coeff q (n + 1) * (a * q) ^ (n + 1)) +
          a * (∑' n : ℕ, QGamma.coeff q n * a ^ n) := by
        simp_rw [hterm]
        rw [ht'.tsum_add (h.mul_left _), tsum_mul_left]
        ring
      _ = _ := by
        have htail : 1 + (∑' n : ℕ, QGamma.coeff q (n + 1) * (a * q) ^ (n + 1)) =
            ∑' n : ℕ, QGamma.coeff q n * (a * q) ^ n := by
          simpa only [Finset.sum_range_one, pow_zero, mul_one, hzero] using ht.sum_add_tsum_nat_add 1
        rw [htail]
  linear_combination hdecomp

private theorem QGamma.series_zero (q : ℝ) : QGamma.series q 0 = 1 := by
  unfold QGamma.series
  rw [tsum_eq_single 0]
  · simp [QGamma.coeff, QGamma.prodRange]
  · intro b hb
    simp [zero_pow hb]

private theorem QGamma.series_tendsto_zero_argument {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    Tendsto (QGamma.series q) (𝓝[≥] (0 : ℝ)) (𝓝 1) := by
  have hhalf : Summable (fun n : ℕ => QGamma.coeff q n * (1 / 2 : ℝ) ^ n) :=
    QGamma.series_summable hq hq' (by norm_num) (by norm_num)
  have hc : ContinuousOn (QGamma.series q) (Icc 0 (1 / 2)) := by
    refine continuousOn_tsum ?_ hhalf ?_
    · intro n
      exact (continuous_const.mul (continuous_id.pow n)).continuousOn
    · intro n a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (QGamma.coeff_pos hq hq' n).le (pow_nonneg ha.1 _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 ha.2 _) (QGamma.coeff_pos hq hq' n).le
  have ht := hc 0 (show (0 : ℝ) ∈ Icc 0 (1 / 2) from ⟨le_rfl, by norm_num⟩)
  rw [ContinuousWithinAt, QGamma.series_zero] at ht
  exact ht.mono_left (by
    rw [show Icc (0 : ℝ) (1 / 2) = Ici 0 ∩ Iic (1 / 2) by ext; rfl, nhdsWithin_inter_of_mem'
      (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))])

private theorem QGamma.series_eq_inv {q a : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (ha : 0 ≤ a)
    (ha' : a < 1) : QGamma.series q a = (QGamma.prodLimit q a)⁻¹ := by
  have harg (n : ℕ) : a * q ^ n < 1 :=
    (show a * q ^ n ≤ a by
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hq hq'.le) ha).trans_lt ha'
  have hfun (n : ℕ) : QGamma.prodRange q a n * QGamma.series q a =
      QGamma.series q (a * q ^ n) := by
    induction n with
    | zero => simp [QGamma.prodRange]
    | succ n ih =>
      rw [show QGamma.prodRange q a (n + 1) =
        QGamma.prodRange q a n * (1 - a * q ^ n) from Finset.prod_range_succ _ _,
        mul_right_comm, ih, mul_comm, QGamma.series_step hq hq'
          (mul_nonneg ha (pow_nonneg hq _)) (harg n), pow_succ, ← mul_assoc]
  have hzero : Tendsto (fun n : ℕ => a * q ^ n) atTop (𝓝 (0 : ℝ)) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq')
      (f := fun _ : ℕ => a)
  have hzero' : Tendsto (fun n : ℕ => a * q ^ n) atTop (𝓝[≥] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, Eventually.of_forall fun n => mul_nonneg ha (pow_nonneg hq n)⟩
  have hl := (QGamma.prodLimit_spec hq hq' ha ha').1.tendsto_prod_nat.mul_const (QGamma.series q a)
  have hr := (QGamma.series_tendsto_zero_argument hq hq').comp hzero'
  have he : QGamma.prodLimit q a * QGamma.series q a = 1 :=
    tendsto_nhds_unique hl (hr.congr fun n => (hfun n).symm)
  have hp := (QGamma.prodLimit_spec hq hq' ha ha').2.ne'
  rw [← one_div]
  apply (eq_div_iff hp).2
  rwa [mul_comm]
open Set Filter Topology
open scoped BigOperators Matrix

private theorem QGamma.pow_sum_injective (m : ℕ) (x : Fin m → ℝ) (e : Fin m → ℕ)
    (hx : StrictMono x) (hp : ∀ i, 0 < x i) (he : StrictMono e) (c : Fin m → ℝ)
    (hzero : ∀ i, (∑ j, c j * x i ^ e j) = 0) : c = 0 := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let f := fun t : ℝ => ∑ j : Fin (n + 1), c j * t ^ (e j - e 0)
    have hf (i : Fin (n + 1)) : f (x i) = 0 := by
      have hx0 : x i ^ e 0 ≠ 0 := (pow_pos (hp i) _).ne'
      apply (mul_left_cancel₀ hx0)
      rw [mul_zero, ← hzero i]
      unfold f
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, mul_comm (x i ^ e 0) (c j), mul_assoc, ← pow_add,
        Nat.add_sub_of_le (he.monotone (Fin.zero_le j))]
    let d := fun j : Fin n => e j.succ - e 0
    let e' := fun j : Fin n => d j - 1
    let c' := fun j : Fin n => c j.succ * (d j : ℝ)
    have hd j : 0 < d j := Nat.sub_pos_of_lt (he (Fin.succ_pos j))
    have he' : StrictMono e' := by
      intro i j hij
      have h1 := he (Fin.succ_lt_succ_iff.mpr hij)
      have h2 := he (Fin.succ_pos i)
      dsimp [e', d]
      omega
    have hdf (t : ℝ) : HasDerivAt f (∑ j : Fin n, c' j * t ^ e' j) t := by
      have hterms (j : Fin n) :
          HasDerivAt (fun t : ℝ => c j.succ * t ^ d j) (c' j * t ^ e' j) t := by
        simpa [c', e', mul_assoc, id] using
          (((hasDerivAt_id t).pow (d j)).const_mul (c j.succ))
      have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hterms j
      have H := (hasDerivAt_const t (c 0)).add hsum
      convert H using 1
      · ext s
        simp [f, d, Fin.sum_univ_succ]
      · simp
    have hR (i : Fin n) :
        ∃ t ∈ Ioo (x i.castSucc) (x i.succ), (∑ j : Fin n, c' j * t ^ e' j) = 0 := by
      exact exists_hasDerivAt_eq_zero (hx (Fin.castSucc_lt_succ_iff.mpr le_rfl))
        (fun t _ => (hdf t).continuousAt.continuousWithinAt)
        ((hf i.castSucc).trans (hf i.succ).symm) (fun t _ => hdf t)
    choose y hy hroot using hR
    have hymono : StrictMono y := by
      intro i j hij
      exact (hy i).2.trans_le ((hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans (hy j).1.le)
    have hypos (i : Fin n) : 0 < y i := (hp i.castSucc).trans (hy i).1
    have hc' := ih y e' hymono hypos he' c' hroot
    have hcs (i : Fin n) : c i.succ = 0 := by
      have h := congrFun hc' i
      exact (mul_eq_zero.mp h).resolve_right (Nat.cast_ne_zero.mpr (hd i).ne')
    have h0 : c 0 = 0 := by
      simpa [f, Fin.sum_univ_succ, hcs] using hf 0
    funext i
    exact Fin.cases h0 hcs i

private noncomputable def QGamma.powerMatrix {m : ℕ} (x : Fin m → ℝ) (e : Fin m → ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => x i ^ e j

private theorem QGamma.power_det_ne_zero {m : ℕ} {x : Fin m → ℝ} {e : Fin m → ℕ}
    (hx : StrictMono x) (hp : ∀ i, 0 < x i) (he : StrictMono e) :
    (QGamma.powerMatrix x e).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hc
  refine QGamma.pow_sum_injective m x e hx hp he c fun i => ?_
  simpa [QGamma.powerMatrix, Matrix.mulVec, dotProduct, mul_comm] using congrFun hz i

private theorem QGamma.power_det_pos (m : ℕ) (x : Fin m → ℝ) (e : Fin m → ℕ)
    (hx : StrictMono x) (hp : ∀ i, 0 < x i) (he : StrictMono e) :
    0 < (QGamma.powerMatrix x e).det := by
  induction m with
  | zero => simp
  | succ n ih =>
    let E := fun i : Fin (n + 1) => e i - e 0
    have hE : StrictMono E := by
      intro i j hij
      have hi := he.monotone (Fin.zero_le i)
      have hj := he hij
      dsimp [E]
      omega
    have hnorm : QGamma.powerMatrix x e =
        Matrix.diagonal (fun i => x i ^ e 0) * QGamma.powerMatrix x E := by
      ext i j
      simp only [Matrix.diagonal_mul, QGamma.powerMatrix]
      rw [← pow_add, Nat.add_sub_of_le (he.monotone (Fin.zero_le j))]
    rw [hnorm, Matrix.det_mul, Matrix.det_diagonal]
    apply mul_pos (Finset.prod_pos fun i _ => pow_pos (hp i) _)
    let X (t : ℝ) : Fin (n + 1) → ℝ := Fin.cons t (fun i : Fin n => x i.succ)
    let D := fun t : ℝ => (QGamma.powerMatrix (X t) E).det
    have hmat : Continuous (fun t : ℝ => QGamma.powerMatrix (X t) E) := by
      apply continuous_matrix
      intro i j
      refine Fin.cases ?_ (fun k => ?_) i
      · change Continuous (fun t : ℝ => t ^ E j)
        exact continuous_id.pow _
      · change Continuous (fun _ : ℝ => x k.succ ^ E j)
        exact continuous_const
    have hD : Continuous D := hmat.matrix_det
    have heal (i : Fin n) : E i.succ ≠ 0 :=
      (Nat.sub_pos_of_lt (he (Fin.succ_pos i))).ne'
    have hD0 : 0 < D 0 := by
      have H := ih (fun i : Fin n => x i.succ) (fun j : Fin n => E j.succ)
        (hx.comp Fin.strictMono_succ) (fun i => hp i.succ) (hE.comp Fin.strictMono_succ)
      unfold D
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      simp only [QGamma.powerMatrix, X, Fin.cons_zero, E, Nat.sub_self, pow_zero, Fin.val_zero,
        pow_zero, mul_one, one_mul, zero_pow (heal _), mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      convert H using 2
      ext i j
      rfl
    have hX : X (x 0) = x := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have hz (t : ℝ) (htt : 0 < t) (htx : t ≤ x 0) : D t ≠ 0 := by
      apply QGamma.power_det_ne_zero (he := hE)
      · exact Fin.strictMono_cons.mpr
          ⟨fun i => htx.trans_lt (hx (Fin.succ_pos i)), hx.comp Fin.strictMono_succ⟩
      · intro i
        exact Fin.cases htt (fun j => hp j.succ) i
    suffices h : 0 < D (x 0) by simpa only [D, hX] using h
    by_contra! h
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (hp 0).le hD.continuousOn
      (show (0 : ℝ) ∈ Icc (D (x 0)) (D 0) from ⟨h, hD0.le⟩)
    have htpos : 0 < t := lt_of_le_of_ne ht.1 fun he => hD0.ne' (he ▸ ht0)
    exact hz t htpos ht.2 ht0
open scoped BigOperators Matrix

private theorem QGamma.sign_square {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> norm_num [h]

private theorem QGamma.rect_det_expand {m N : ℕ} (A B : Matrix (Fin m) (Fin N) ℝ) :
    (A * Bᵀ).det =
      ∑ f : Fin m → Fin N, (A.submatrix id f).det * ∏ i, B i (f i) := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib]
  ring

private theorem QGamma.rect_det_symmetrize {m N : ℕ} (A B : Matrix (Fin m) (Fin N) ℝ) :
    (m.factorial : ℝ) * (A * Bᵀ).det =
        ∑ f : Fin m → Fin N, (A.submatrix id f).det * (B.submatrix id f).det := by
  calc
    _ = ∑ σ : Equiv.Perm (Fin m), (A * Bᵀ).det := by simp [Fintype.card_perm]
    _ = ∑ σ : Equiv.Perm (Fin m), ∑ f : Fin m → Fin N,
        (A.submatrix id f).det * ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i, B (σ i) (f i)) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [QGamma.rect_det_expand A B]
      refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin N))) _ _ fun f => ?_
      change (A.submatrix id f).det * (∏ i, B i (f i)) =
        (A.submatrix id (f ∘ σ)).det * ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (∏ i, B (σ i) (f (σ i)))
      have hA : A.submatrix id (f ∘ σ) = (A.submatrix id f).submatrix id σ := rfl
      have hprod : (∏ i, B (σ i) (f (σ i))) = ∏ i, B i (f i) :=
        Equiv.prod_comp σ (fun i => B i (f i))
      rw [hA, Matrix.det_permute', hprod]
      symm
      calc
        _ = (A.submatrix id f).det *
            (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) *
              (∏ i, B i (f i)) := by ring
        _ = _ := by rw [QGamma.sign_square, mul_one]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      rw [Matrix.det_apply' (B.submatrix id f), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [Matrix.submatrix_apply, id_eq]
      ring
private theorem QGamma.power_comp_perm {m : ℕ} (x : Fin m → ℝ) (e : Fin m → ℕ)
    (σ : Equiv.Perm (Fin m)) :
    (QGamma.powerMatrix x (e ∘ σ)).det =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (QGamma.powerMatrix x e).det :=
  Matrix.det_permute' σ (QGamma.powerMatrix x e)

private theorem QGamma.power_det_product_nonneg {m : ℕ} {x y : Fin m → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hxp : ∀ i, 0 < x i) (hyp : ∀ j, 0 < y j)
    (e : Fin m → ℕ) : 0 ≤ (QGamma.powerMatrix x e).det * (QGamma.powerMatrix y e).det := by
  classical
  by_cases he : Function.Injective e
  · let σ := Tuple.sort e
    have hsort : StrictMono (e ∘ σ) :=
      (Tuple.monotone_sort e).strictMono_of_injective (he.comp σ.injective)
    have hprod := mul_pos (QGamma.power_det_pos m x (e ∘ σ) hx hxp hsort)
      (QGamma.power_det_pos m y (e ∘ σ) hy hyp hsort)
    rw [QGamma.power_comp_perm, QGamma.power_comp_perm] at hprod
    rw [mul_mul_mul_comm, QGamma.sign_square, one_mul] at hprod
    exact hprod.le
  · obtain ⟨i, j, heq, hij⟩ : ∃ i j, e i = e j ∧ i ≠ j := by simpa [Function.Injective] using he
    rw [Matrix.det_zero_of_column_eq hij (M := QGamma.powerMatrix x e)
      (fun k => by simp [QGamma.powerMatrix, heq]), zero_mul]

private noncomputable def QGamma.momentMatrix {m : ℕ} (c : ℕ → ℝ) (x y : Fin m → ℝ)
    (N : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => ∑ k ∈ range N, c k * (x i * y j) ^ k

private theorem QGamma.momentMatrix_expansion {m : ℕ} (c : ℕ → ℝ) (x y : Fin m → ℝ)
    (N : ℕ) :
    (m.factorial : ℝ) * (QGamma.momentMatrix c x y N).det =
      ∑ f : Fin m → Fin N, (∏ i, c (f i)) *
        ((QGamma.powerMatrix x (fun i => (f i : ℕ))).det *
          (QGamma.powerMatrix y (fun i => (f i : ℕ))).det) := by
  let A : Matrix (Fin m) (Fin N) ℝ := fun i k => x i ^ (k : ℕ)
  let B : Matrix (Fin m) (Fin N) ℝ := fun i k => y i ^ (k : ℕ) * c k
  have hM : QGamma.momentMatrix c x y N = A * Bᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [QGamma.momentMatrix, Matrix.transpose_apply]
    dsimp only [A, B]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow]
    ring
  rw [hM, QGamma.rect_det_symmetrize]
  apply Finset.sum_congr rfl
  intro f _
  have hA : A.submatrix id f = QGamma.powerMatrix x (fun i => (f i : ℕ)) := rfl
  have hB : B.submatrix id f = QGamma.powerMatrix y (fun i => (f i : ℕ)) *
      Matrix.diagonal (fun i => c (f i)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    rfl
  rw [hA, hB, Matrix.det_mul, Matrix.det_diagonal]
  ring

private noncomputable def QGamma.momentLimit {m : ℕ} (c : ℕ → ℝ) (x y : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => ∑' k : ℕ, c k * (x i * y j) ^ k

private theorem QGamma.momentLimit_pos {m : ℕ} {c : ℕ → ℝ} {x y : Fin m → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hxp : ∀ i, 0 < x i) (hyp : ∀ i, 0 < y i)
    (hc : ∀ k, 0 < c k) (hs : ∀ i j, Summable (fun k : ℕ => c k * (x i * y j) ^ k)) :
    0 < (QGamma.momentLimit c x y).det := by
  let e := fun i : Fin m => (i : ℕ)
  let lower := (∏ i : Fin m, c i) *
        ((QGamma.powerMatrix x e).det * (QGamma.powerMatrix y e).det)
  have hlow : 0 < lower := mul_pos (Finset.prod_pos fun i _ => hc i)
    (mul_pos (QGamma.power_det_pos m x e hx hxp (fun _ _ h => h))
      (QGamma.power_det_pos m y e hy hyp (fun _ _ h => h)))
  have hbound : ∀ᶠ N in atTop, lower ≤ (m.factorial : ℝ) * (QGamma.momentMatrix c x y N).det := by
    filter_upwards [eventually_ge_atTop m] with N hN
    rw [QGamma.momentMatrix_expansion]
    let f : Fin m → Fin N := Fin.castLE hN
    exact Finset.single_le_sum (f := fun g : Fin m → Fin N => (∏ i, c (g i)) *
        ((QGamma.powerMatrix x (fun i => (g i : ℕ))).det *
          (QGamma.powerMatrix y (fun i => (g i : ℕ))).det))
      (fun g _ => mul_nonneg (Finset.prod_nonneg fun i _ => (hc (g i)).le)
        (QGamma.power_det_product_nonneg hx hy hxp hyp (fun i => (g i : ℕ))))
      (Finset.mem_univ f)
  have hlim : Tendsto (QGamma.momentMatrix c x y) atTop (𝓝 (QGamma.momentLimit c x y)) := by
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      (hs i j).hasSum.tendsto_sum_nat
  have hlimDet := tendsto_const_nhds.mul
    (continuous_id.matrix_det.continuousAt.tendsto.comp hlim) (f := fun _ : ℕ => (m.factorial : ℝ))
  have hprod := hlow.trans_le (ge_of_tendsto hlimDet hbound)
  exact pos_of_mul_pos_right hprod (Nat.cast_nonneg _)

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro q hq hq'
  dsimp only
  intro m _ x y hxp hyp hx hy
  let xq : Fin m → ℝ := fun i => q ^ x i.rev
  let yq : Fin m → ℝ := fun j => q ^ y j.rev
  have hxq (i : Fin m) : 0 < xq i := Real.rpow_pos_of_pos hq _
  have hyq (j : Fin m) : 0 < yq j := Real.rpow_pos_of_pos hq _
  have hxq' (i : Fin m) : xq i < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_gt hq hq' (hxp i.rev)
  have hyq' (j : Fin m) : yq j < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_gt hq hq' (hyp j.rev)
  have hxpowers : StrictMono xq := by
    intro i j hij
    exact Real.rpow_lt_rpow_of_exponent_gt hq hq' (hx (Fin.rev_lt_rev.mpr hij))
  have hypowers : StrictMono yq := by
    intro i j hij
    exact Real.rpow_lt_rpow_of_exponent_gt hq hq' (hy (Fin.rev_lt_rev.mpr hij))
  have hargs (i j : Fin m) : xq i * yq j < 1 :=
    (mul_lt_mul_of_pos_left (hyq' j) (hxq i)).trans_le (by simpa using (hxq' i).le)
  have hargs0 (i j : Fin m) : 0 ≤ xq i * yq j := (mul_pos (hxq i) (hyq j)).le
  let c := QGamma.coeff q
  have hMoment : 0 < (QGamma.momentLimit c xq yq).det :=
    QGamma.momentLimit_pos hxpowers hypowers hxq hyq (QGamma.coeff_pos hq.le hq')
      (fun i j => QGamma.series_summable hq.le hq' (hargs0 i j) (hargs i j))
  let l : Fin m → ℝ := fun i => (1 - q) ^ (1 - x i.rev) * QGamma.prodLimit q q
  let r : Fin m → ℝ := fun j => (1 - q) ^ (- y j.rev)
  have hqsub : 0 < 1 - q := sub_pos.mpr hq'
  have hleft (i : Fin m) : 0 < l i := mul_pos (Real.rpow_pos_of_pos hqsub _)
    (QGamma.prodLimit_spec hq.le hq' hq.le hq').2
  have hright (j : Fin m) : 0 < r j := Real.rpow_pos_of_pos hqsub _
  let K : Matrix (Fin m) (Fin m) ℝ := fun i j =>
    (1 - q) ^ (1 - (x i + y j)) *
      (QGamma.prodLimit q q / QGamma.prodLimit q (q ^ (x i + y j)))
  change 0 < K.det
  have hK : K.submatrix Fin.revPerm Fin.revPerm =
      Matrix.diagonal l * QGamma.momentLimit c xq yq * Matrix.diagonal r := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [K, Fin.revPerm_apply, l, r]
    have harg : q ^ (x i.rev + y j.rev) = xq i * yq j := Real.rpow_add hq _ _
    have hfactor : (1 - q) ^ (1 - (x i.rev + y j.rev)) =
        (1 - q) ^ (1 - x i.rev) * (1 - q) ^ (- y j.rev) := by
      rw [← Real.rpow_add hqsub]
      congr 1
      ring
    rw [harg, hfactor]
    change _ = _ * QGamma.series q (xq i * yq j) * _
    rw [QGamma.series_eq_inv hq.le hq' (hargs0 i j) (hargs i j)]
    ring
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm K, hK, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal]
  exact mul_pos (mul_pos (Finset.prod_pos fun i _ => hleft i) hMoment)
    (Finset.prod_pos fun j _ => hright j)
