import Submission.Arrow
/-! # Reconstructing the geometric witness from mixed labels -/
noncomputable section
namespace Erdos1083.Arrow
open Module

section Extension
variable {I K L : Type} [Field K] [Field L] [Fintype I]
    {G : Subfield K} {φ σ : K →+* L}
    {B : LinearMap.BilinForm K (I → K)} {P p : End I K} {e : Dual K (I → K)}

private lemma basis_over (G : Subfield K) (i : I) : Over G (Pi.basisFun K I i) := by
  classical
  intro j
  rw [Pi.basisFun_apply, Pi.single_apply]
  split <;> simp

open scoped Classical in
private lemma map_basis (φ : K →+* L) (i : I) :
    φ ∘ Pi.basisFun K I i = Pi.basisFun L I i := by
  funext j
  simp [Pi.single_apply, apply_ite φ]

/-- Extend the coefficients of a linear functional. -/
private def sentDual (φ : K →+* L) (e : Dual K (I → K)) : Dual L (I → L) :=
  (Pi.basisFun L I).constr L fun i ↦ φ (e (Pi.basisFun K I i))

private lemma sentDual_apply (φ : K →+* L) (e : Dual K (I → K)) (v : I → K) :
    sentDual φ e (φ ∘ v) = φ (e v) := by
  conv_lhs => rw [← (Pi.basisFun L I).sum_repr (φ ∘ v)]
  conv_rhs => rw [← (Pi.basisFun K I).sum_repr v]
  simp only [map_sum, map_smul, Pi.basisFun_repr, Function.comp_apply, sentDual,
    Basis.constr_basis, smul_eq_mul, map_mul]

omit [Fintype I] in
private lemma lift_over {v : I → L} (hv : Over (G.map φ) v) :
    ∃ w, Over G w ∧ φ ∘ w = v := by
  choose w hw hφ using fun i ↦ Subfield.mem_map.mp (hv i)
  exact ⟨w, hw, funext hφ⟩

private lemma sentDual_over (φ : K →+* L) (he : DOver G e) :
    DOver (G.map φ) (sentDual φ e) := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := lift_over hv
  rw [sentDual_apply]
  exact (Subfield.map_mem_map φ).mpr (he _ hw)

private lemma sendLin_over (φ : K →+* L) (hp : LOver G p) :
    LOver (G.map φ) (sendLin φ p) := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := lift_over hv
  rw [sendLin_apply]
  exact fun i ↦ (Subfield.map_mem_map φ).mpr (hp _ hw i)

private lemma sentDual_agree (ha : ∀ a ∈ G, σ a = φ a) (he : DOver G e) :
    sentDual σ e = sentDual φ e := by
  apply (Pi.basisFun L I).ext
  intro i
  simp only [sentDual, Basis.constr_basis]
  exact ha _ (he _ (basis_over G i))

private lemma sendLin_agree (ha : ∀ a ∈ G, σ a = φ a) (hp : LOver G p) :
    sendLin σ p = sendLin φ p := by
  classical
  unfold sendLin
  congr 1
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, LinearMap.toMatrix'_apply, ← Pi.basisFun_apply]
  exact ha _ (hp _ (basis_over G j) i)

private lemma sendB_agree (ha : ∀ a ∈ G, σ a = φ a) (hb : BOver G B) :
    sendB σ B = sendB φ B := by
  classical
  unfold sendB
  congr 1
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, LinearMap.BilinForm.toMatrix'_apply,
    ← Pi.basisFun_apply, ← Pi.basisFun_apply]
  exact ha _ (BOver_of_basis.mp hb i j)

private lemma send_trace (φ : K →+* L) (P : End I K) (e : Dual K (I → K)) (z v : I → K) :
    trace (sendLin φ P) (sentDual φ e) (φ ∘ z) (φ ∘ v) = φ ∘ trace P e z v := by
  unfold trace
  rw [sendLin_apply, sentDual_apply]
  funext i
  simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul]

private lemma send_emit (φ : K →+* L) (B : LinearMap.BilinForm K (I → K)) (e : Dual K (I → K))
    (z v : I → K) : emit (sendB φ B) (sentDual φ e) (φ ∘ z) (φ ∘ v) = φ (emit B e z v) := by
  simp only [emit, sendB_apply, sentDual_apply, map_sub, map_mul, map_ofNat]

private lemma send_factor (φ : K →+* L) (hf : ∀ v, p (P v) = p v) :
    ∀ v, sendLin φ p (sendLin φ P v) = sendLin φ p v := by
  have h : (sendLin φ p).comp (sendLin φ P) = sendLin φ p := by
    apply (Pi.basisFun L I).ext
    intro i
    rw [← map_basis φ i, LinearMap.comp_apply, sendLin_apply, sendLin_apply, hf, sendLin_apply]
  exact LinearMap.congr_fun h

/-- The bilinear vanishing on the residual space persists after scalar extension. -/
private lemma send_null (φ : K →+* L) (hn : ∀ v w, B (v - P v) (w - P w) = 0) :
    ∀ v w, sendB φ B (v - sendLin φ P v) (w - sendLin φ P w) = 0 := by
  let D : End I L := LinearMap.id - sendLin φ P
  have hd (v : I → K) : D (φ ∘ v) = φ ∘ (v - P v) := by
    dsimp only [D, LinearMap.sub_apply, LinearMap.id_apply]
    rw [sendLin_apply]
    exact funext fun i ↦ (map_sub φ _ _).symm
  have hz : LinearMap.BilinForm.comp (sendB φ B) D D = 0 := by
    apply (Pi.basisFun L I).ext
    intro i
    apply (Pi.basisFun L I).ext
    intro j
    change sendB φ B (D (Pi.basisFun L I i)) (D (Pi.basisFun L I j)) = 0
    rw [← map_basis φ i, ← map_basis φ j, hd, hd, sendB_apply, hn, map_zero]
  exact fun v w ↦ LinearMap.congr_fun (LinearMap.congr_fun hz v) w

end Extension

section Geometry
variable {I K : Type} [Field K] {G : Subfield K}
    {B : LinearMap.BilinForm K (I → K)} {P p : End I K} {e : Dual K (I → K)}
    {u z r : I → K} {s : K}

private lemma project_trace (hf : ∀ v, p (P v) = p v) (hk : p z = 0)
    (ht : trace P e z u = r) : p u = p r := by
  rw [← ht, trace, map_sub, map_smul, hk, smul_zero, sub_zero, hf]

private lemma Packet.diff (h : Packet B P p e u z r s) :
    P u - P (p u) = (e u - e (p u)) • z := by
  rw [sub_smul]
  exact sub_eq_sub_iff_sub_eq_sub.mp (h.right.trans h.left.symm)

/-- Equality of the two labels forces the chord of the two null points to be null. -/
private lemma Packet.orthogonal [CharZero K] (h : Packet B P p e u z r s) :
    B (p u) u = 0 := by
  let v := u - p u
  let a := e u - e (p u)
  have hv : P v = a • z := (map_sub P _ _).trans h.diff
  have he : 2 * B z v = B z z * a := by
    dsimp only [v, a]
    rw [map_sub, mul_sub, mul_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp (h.right'.trans h.left'.symm)
  have h0 : B v v = 0 := by
    have hn := h.null v v
    rw [hv, B.sub_left, B.sub_right v v (a • z), B.sub_right (a • z) v (a • z),
      h.sym.eq v (a • z), B.smul_left, B.smul_left, B.smul_right] at hn
    linear_combination hn + a * he
  dsimp only [v] at h0
  rw [B.sub_left, B.sub_right, B.sub_right, h.xnull, h.ynull, h.sym.eq u (p u)] at h0
  have ht : 2 * B (p u) u = 0 := by linear_combination -h0
  exact (mul_eq_zero.mp ht).resolve_left two_ne_zero

/-- The nonzero difference of the two heights recovers the direction `z`,
then either point recovers `r` and `s`. -/
private lemma Packet.recover (h : Packet B P p e u z r s) (hb : BOver G B)
    (hP : LOver G P) (he : DOver G e) (hp : LOver G p) (hu : Over G u) :
    Over G z ∧ Over G r ∧ s ∈ G := by
  have hx := hp u hu
  have hz : Over G z := by
    intro i
    have hi := congrFun h.diff i
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    have hm := G.div_mem (G.sub_mem (hP _ hu i) (hP _ hx i)) (G.sub_mem (he _ hu) (he _ hx))
    rw [hi, mul_div_cancel_left₀ _ (sub_ne_zero.mpr h.gap.symm)] at hm
    exact hm
  refine ⟨hz, ?_, ?_⟩
  · rw [← h.right]
    exact fun i ↦ G.sub_mem (hP _ hu i) (G.mul_mem (he _ hu) (hz i))
  · rw [← h.right']
    exact G.sub_mem (G.mul_mem (by simp) (hb _ _ hz hu)) (G.mul_mem (hb _ _ hz hz) (he _ hu))

variable [Fintype I]

omit [Field K] in
private lemma forall_data {R : K → Prop} : (∀ a ∈ data z r s, R a) ↔
    (∀ i, R (z i)) ∧ (∀ i, R (r i)) ∧ R s := by
  classical
  rw [data, Finset.forall_mem_union, Finset.forall_mem_union]
  simp [vals, and_assoc]

open scoped Classical in
private lemma Packet.left_over {x : Finset K} (h : Packet B P p e u z r s)
    (he : DOver G e) (hp : LOver (adj G x) p) : e (p u) ∈ adj G (x ∪ data z r s) := by
  have hf : ∀ a ∈ data z r s, a ∈ adj G (x ∪ data z r s) :=
    fun _ ha ↦ mem_adj (Finset.mem_union_right _ ha)
  have hr : Over (adj G (x ∪ data z r s)) r := (forall_data.mp hf).2.1
  rw [project_trace h.factor h.kill h.right]
  exact he.mono (le_adj G _) _ (hp.mono (adj_mono le_rfl Finset.subset_union_left) _ hr)

variable {L : Type} [Field L] {φ σ : K →+* L}

/-- Mix the projection sent along `φ` with the point sent along `σ`.
Their common trace identifies the projected point with `φ ∘ (p u)`. -/
private lemma Packet.mix (h : Packet B P p e u z r s) (hb : BOver G B)
    (hP : LOver G P) (he : DOver G e) (ha : ∀ a ∈ G, σ a = φ a)
    (hd : ∀ a ∈ data z r s, σ a = φ a) (hg : φ (e (p u)) ≠ σ (e u)) :
    Packet (sendB φ B) (sendLin φ P) (sendLin φ p) (sentDual φ e)
      (σ ∘ u) (φ ∘ z) (φ ∘ r) (φ s) := by
  obtain ⟨hz, hr, hs⟩ := forall_data.mp hd
  have hz' : σ ∘ z = φ ∘ z := funext hz
  have hr' : σ ∘ r = φ ∘ r := funext hr
  have hB' := sendB_agree ha hb
  have hP' := sendLin_agree ha hP
  have he' := sentDual_agree ha he
  have hy : trace (sendLin φ P) (sentDual φ e) (φ ∘ z) (σ ∘ u) = φ ∘ r := by
    rw [← hP', ← he', ← hz', send_trace, h.right, hr']
  have hy' : emit (sendB φ B) (sentDual φ e) (φ ∘ z) (σ ∘ u) = φ s := by
    rw [← hB', ← he', ← hz', send_emit, h.right', hs]
  have hf := send_factor φ h.factor
  have hk : sendLin φ p (φ ∘ z) = 0 := by
    rw [sendLin_apply, h.kill]
    exact funext fun _ ↦ map_zero φ
  have hx : sendLin φ p (σ ∘ u) = φ ∘ (p u) := by
    rw [project_trace hf hk hy, sendLin_apply, project_trace h.factor h.kill h.right]
  refine ⟨sendB_symm φ h.sym, send_null φ h.null, hf, hk, ?_, ?_, ?_, ?_, hy, ?_, hy'⟩
  · rw [hx, sentDual_apply, ← he', sentDual_apply]
    exact hg
  · rw [hx, sendB_apply, h.xnull, map_zero]
  · rw [← hB', sendB_apply, h.ynull, map_zero]
  · rw [hx, send_trace, h.left]
  · rw [hx, send_emit, h.left']

end Geometry

variable {I K L : Type} [Field K] [CharZero K] [Uncountable K] [Fintype I] [Field L] [Algebra K L]
    [IsAlgClosed L] [IsAlgClosure K L] {G : Subfield K}
    {B : LinearMap.BilinForm K (I → K)} {P p : End I K} {e : Dual K (I → K)}
    {u z r : I → K} {s : K} {x y : Finset K} {τ : K →+* L}

lemma Packet.gain (h : Packet B P p e u z r s) (hc : Countable G) (hg : acl G = G)
    (hb : BOver G B) (hP : LOver G P) (he : DOver G e)
    (hp : LOver (adj G x) p) (hu : Over (adj G y) u)
    (hτ : ∀ a ∈ G, τ a = algebraMap K L a)
    (hn : sendB (algebraMap K L) B (sendLin (algebraMap K L) p (τ ∘ u)) (τ ∘ u) ≠ 0) :
    rk (adj G x) (data z r s) + rk (adj G y) (data z r s) < rk G (data z r s) := by
  classical
  by_contra! hle
  obtain ⟨σ, hσ, hne, hsep⟩ := fresh_mixed L hc hg hle
  let φ := algebraMap K L
  have ha : ∀ a ∈ G, σ a = φ a := fun _ ha ↦ hσ _ (le_adj G _ ha)
  have hd : ∀ a ∈ data z r s, σ a = φ a := fun _ ha ↦ hσ _ (mem_adj ha)
  have hgap := hne _ (h.left_over he hp) _ (he.mono (le_adj G y) _ hu) h.gap
  have hm := h.mix hb hP he ha hd hgap
  -- Both the left projection and the right point are defined over the mixed field.
  let H := adj (G.map φ) (x.image φ ∪ y.image σ)
  have hG : G.map φ ≤ H := le_adj _ _
  have hx : (adj G x).map φ ≤ H := by
    rw [adj_map]
    exact adj_mono le_rfl Finset.subset_union_left
  have hy : (adj G y).map σ ≤ H := by
    rw [adj_map]
    refine adj_mono ?_ Finset.subset_union_right
    apply Subfield.map_le_iff_le_comap.mpr
    intro a ha'
    rw [Subfield.mem_comap, ha _ ha']
    exact (Subfield.map_mem_map φ).mpr ha'
  have hf : ∀ w ∈ data z r s, φ w ∈ H := by
    rw [forall_data]
    exact hm.recover ((sendB_over φ hb).mono hG) ((sendLin_over φ hP).mono hG)
      ((sentDual_over φ he).mono hG) ((sendLin_over φ hp).mono hx)
      (fun i ↦ hy ((Subfield.map_mem_map σ).mpr (hu i)))
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  exact hn ((hsep hf).bilin hb hp hu hτ hm.orthogonal)

end Erdos1083.Arrow
