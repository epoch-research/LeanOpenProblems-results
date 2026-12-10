import Submission.TwinPacket
import Submission.TwinBoxes
import Submission.F96SupportReal
import Submission.F96TwinLaw
/-! Paired circumcircles. -/
noncomputable section
namespace Erdos104.TwinPhysical
open Finset TwinRows TwinPacket
open scoped ComplexConjugate
attribute [local instance low] Classical.propDecidable
def affix (z : ℂ) : Pt ℂ := (z, conj z)
theorem affix_injective : Function.Injective affix := fun _ _ h => congrArg Prod.fst h
@[simp] theorem affix_inj {z w : ℂ} : affix z = affix w ↔ z = w := affix_injective.eq_iff
@[simp] theorem affix_add (z w : ℂ) : affix (z + w) = affix z + affix w :=
  Prod.ext rfl (map_add _ _ _)
theorem d_affix (z w : ℂ) : TwinRows.d (affix z) (affix w) = (dist z w ^ 2 : ℝ) := by
  change (z - w) * (conj z - conj w) = _
  rw [← map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, dist_eq_norm]
private theorem unit_affix {z w : ℂ} (h : dist z w = 1) : TwinRows.d (affix z) (affix w) = 1 := by
  simp [d_affix, h]
def D (Q : Finset ℂ) (a b c r : Q → ℂ) (x : ℂ → ℂ) : Diagram Q ℂ where
  a := affix ∘ a
  b := affix ∘ b
  c := affix ∘ c
  mate := affix ∘ x ∘ Prod.fst
  q := affix ∘ Subtype.val
  r := affix ∘ r
variable {Q : Finset ℂ} {a b c r : Q → ℂ} {x : ℂ → ℂ}
local notation "P" => D Q a b c r x
abbrev Marks {Q : Finset ℂ} (a b c r : Q → ℂ) (x : ℂ → ℂ) : Prop := ∀ q,
  x (c q) ≠ c q ∧ r q = a q + b q - q.val ∧ r q ≠ q.val ∧
  F96SupportLift.Ordinary (a q) (b q) (c q) q.val ∧
  F96SupportLift.Ordinary (a q) (b q) (x (c q)) (r q)
theorem Marks.ordinary (h : Marks a b c r x) (q : Q) :
    F96SupportLift.Ordinary (a q) (b q) (c q) q.val := (h q).2.2.2.1
theorem actual (hr : Function.Injective r) (h : Marks a b c r x) : (P).Actual univ where
  star q _ := by
    obtain ⟨_, hopp, _, hq, ht⟩ := h q
    refine ⟨unit_affix hq.2.1, unit_affix hq.2.2.1, unit_affix hq.2.2.2,
      unit_affix ht.2.1, unit_affix ht.2.2.1, unit_affix ht.2.2.2, ?_⟩
    change affix q.val + affix (r q) = affix (a q) + affix (b q)
    rw [← affix_add, ← affix_add, hopp, add_sub_cancel]
  ac q _ := affix_injective.ne (h.ordinary q).1.2.1
  ac' q _ := affix_injective.ne (h q).2.2.2.2.1.2.1
  bc q _ := affix_injective.ne (h.ordinary q).1.2.2
  bc' q _ := affix_injective.ne (h q).2.2.2.2.1.2.2
  ab q _ := affix_injective.ne (h.ordinary q).1.1
  qinj := (affix_injective.comp Subtype.val_injective).injOn
  rinj := (affix_injective.comp hr).injOn
theorem fst_injOn_range : Set.InjOn Prod.fst (Set.range affix) := by
  rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ h
  exact congrArg affix h
theorem fst_injOn (T : Finset Q) : Set.InjOn Prod.fst
    (↑(T.image (P).c ∪ (T.image (P).c).image (P).mate) : Set (Pt ℂ)) := by
  apply fst_injOn_range.mono
  intro v hv
  rcases mem_union.mp hv with h | h
  · obtain ⟨e, _, rfl⟩ := mem_image.mp h
    exact ⟨c e, rfl⟩
  · obtain ⟨w, _, rfl⟩ := mem_image.mp h
    exact ⟨x w.1, rfl⟩
theorem mate_injOn (hx : Set.InjOn x (univ.image c)) (T : Finset Q) :
    Set.InjOn (P).mate (T.image (P).c) := by
  intro v hv w hw h
  obtain ⟨i, _, rfl⟩ := mem_image.mp hv
  obtain ⟨k, _, rfl⟩ := mem_image.mp hw
  exact congrArg affix (hx (mem_image_of_mem c (mem_univ i))
    (mem_image_of_mem c (mem_univ k)) (congrArg Prod.fst h))
theorem mate_ne (h : Marks a b c r x) (T : Finset Q) : ∀ v ∈ T.image (P).c, (P).mate v ≠ v := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := mem_image.mp hv
  exact affix_injective.ne (h i).1
theorem ab_two {dec : DecidableEq ℂ} (hord : ∀ e : Q, F96SupportLift.Ordinary (a e) (b e) (c e) e.val)
    (T : Finset Q) (u v : ℂ) : (T.filter fun e => a e = u ∧ b e = v).card ≤ 2 := by
  apply le_of_not_gt
  intro hg
  obtain ⟨i, k, t, hi, hk, ht, hik, hit, hkt⟩ := two_lt_card_iff.mp hg
  let unit (q : Q) (hq : a q = u ∧ b q = v) : dist q.val u = 1 ∧ dist q.val v = 1 := by
    rw [← hq.1, ← hq.2]; exact ⟨(hord q).2.1, (hord q).2.2.1⟩
  have uv := (mem_filter.mp hi).2
  have huv : u ≠ v := uv.1 ▸ uv.2 ▸ (hord i).1.1
  have hi' := unit i uv
  have hk' := unit k (mem_filter.mp hk).2
  have ht' := unit t (mem_filter.mp ht).2
  exact (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    Complex.finrank_real_complex huv (Subtype.val_injective.ne hik) hi'.1 hk'.1 ht'.1 hi'.2 hk'.2 ht'.2).elim
      (Subtype.val_injective.ne hit.symm) (Subtype.val_injective.ne hkt.symm)
section RoleCards
variable [DecidableEq (Pt ℂ)]
theorem card_image_affix {E : Type*} (T : Finset E) (f : E → ℂ) :
    (T.image (affix ∘ f)).card = (T.image f).card := by
  rw [image_comp, card_image_of_injective _ affix_injective]
@[simp] theorem a_card (T : Finset Q) : (T.image (P).a).card = (T.image a).card := card_image_affix T a
@[simp] theorem b_card (T : Finset Q) : (T.image (P).b).card = (T.image b).card := card_image_affix T b
@[simp] theorem c_card (T : Finset Q) : (T.image (P).c).card = (T.image c).card := card_image_affix T c
@[simp] theorem mate_card (T : Finset Q) :
    (T.image ((P).mate ∘ (P).c)).card = (T.image (x ∘ c)).card := card_image_affix T (x ∘ c)
end RoleCards
def layout {E U V : Type*} (d : Diagram E ℂ) (l : ℂ → U) (s : ℂ → V) :
    TwinBoxes.Layout E (Pt ℂ) (Pt ℂ) (Pt ℂ) U V :=
  ⟨d.a, d.b, d.c, l ∘ Prod.fst, s ∘ Prod.fst⟩
theorem bounds_of_raw (l s : ℂ → ℕ) {T : Finset Q} {n K J L : ℕ}
    (h : (⟨a, b, c, l, s⟩ : TwinBoxes.Layout Q ℂ ℂ ℂ ℕ ℕ).Bounds T n K J L) :
    (layout P l s).Bounds T n K J L := by
  let : DecidableEq (Pt ℂ) := Classical.decEq _
  let : DecidableEq ℂ := Classical.decEq _
  let : DecidableEq ℕ := Classical.decEq _
  have names (f : Q → ℂ) (name : ℂ → ℕ) :
      (T.image (affix ∘ f)).image (name ∘ Prod.fst) = (T.image f).image name := by
    simp only [image_image]; rfl
  have width (f : Q → ℂ) (name : ℂ → ℕ) (u : ℕ) :
      ((T.image (affix ∘ f)).filter fun w => name w.1 = u).card =
      ((T.image f).filter fun z => name z = u).card := by
    rw [image_comp, filter_image]; exact card_image_of_injective _ affix_injective
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h.dense⟩
  · change (T.image (affix ∘ c)).card ≤ _
    rw [image_comp, card_image_of_injective _ affix_injective]; exact h.c_card
  · intro u v
    apply (card_le_card ?_).trans (h.ab_two u.1 v.1)
    intro e he
    obtain ⟨he, hu, hv⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he, congrArg Prod.fst hu, congrArg Prod.fst hv⟩
  · intro u hu
    change u ∈ (T.image (affix ∘ a)).image (l ∘ Prod.fst) at hu
    rw [names] at hu
    exact (width a l u).trans_le (h.a_width u hu)
  · intro v hv
    change v ∈ (T.image (affix ∘ b)).image (s ∘ Prod.fst) at hv
    rw [names] at hv
    exact (width b s v).trans_le (h.b_width v hv)
  · change ((T.image (affix ∘ a)).image (l ∘ Prod.fst)).card * K ≤ _
    rw [names]; exact h.a_names
  · change ((T.image (affix ∘ b)).image (s ∘ Prod.fst)).card * K ≤ _
    rw [names]; exact h.b_names
  · intro v hv
    obtain ⟨e, he, rfl⟩ := mem_image.mp hv
    change ((T.filter fun i => affix (c i) = affix (c e)).image _).card * K ≤ _
    simp only [affix_inj]
    exact h.visits_le (c e) (mem_image_of_mem c he)
open MvPolynomial
private abbrev CP := MvPolynomial (Fin 2) ℂ
private abbrev RP := MvPolynomial (Fin 2) ℝ
private def splitVars : Fin 2 → CP :=
  ![X 0 + C Complex.I * X 1, X 0 - C Complex.I * X 1]
private def cartVars : Fin 2 → CP :=
  ![C (1/2 : ℂ) * (X 0 + X 1), C (1/(2*Complex.I)) * (X 0 - X 1)]
private theorem undo_sub (p : CP) : bind₁ cartVars (bind₁ splitVars p) = p := by
  have hI : (C Complex.I : CP) * C (1/(2*Complex.I)) = C (1/2 : ℂ) := by
    rw [← map_mul]; congr 1; field_simp
  have hh : (C (1/2 : ℂ) : CP) + C (1/2 : ℂ) = 1 := by rw [← map_add]; norm_num
  have h₀ : bind₁ cartVars (X 0) = C (1/2 : ℂ) * (X 0 + X 1) := bind₁_X_right _ _
  have h₁ : bind₁ cartVars (C Complex.I * X 1) = C (1/2 : ℂ) * (X 0 - X 1) := by
    rw [map_mul, bind₁_C_right, bind₁_X_right]
    change C Complex.I * (C (1/(2*Complex.I)) * _) = _
    rw [← mul_assoc, hI]
  have hvars : (fun i => bind₁ cartVars (splitVars i)) = X := by
    funext i
    fin_cases i
    · change bind₁ cartVars (_ + _) = X 0
      rw [map_add, h₀, h₁]; linear_combination (X 0 : CP) * hh
    · change bind₁ cartVars (_ - _) = X 1
      rw [map_sub, h₀, h₁]; linear_combination (X 1 : CP) * hh
  rw [bind₁_bind₁, hvars, bind₁_X_left]; rfl
private theorem deg_linear_sub (Y : Fin 2 → CP) (hY : ∀ i, (Y i).totalDegree ≤ 1) (p : CP) :
    (bind₁ Y p).totalDegree ≤ p.totalDegree := by
  have hs : bind₁ Y p = ∑ t ∈ p.support, bind₁ Y (monomial t (coeff t p)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hs]
  apply totalDegree_finsetSum_le
  intro t ht
  rw [bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, Nat.zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree ht)
  exact sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left (t i) (hY i)).trans_eq (Nat.mul_one _))
private theorem degree_sub (p : CP) : (bind₁ splitVars p).totalDegree = p.totalDegree := by
  have hk (z : ℂ) (f : CP) : (C z * f).totalDegree ≤ f.totalDegree :=
    (totalDegree_mul _ _).trans (by simp)
  have h₀ : (X 0 : CP).totalDegree ≤ 1 := by simp
  have h₁ : (X 1 : CP).totalDegree ≤ 1 := by simp
  have plus {f g : CP} (hf : f.totalDegree ≤ 1) (hg : g.totalDegree ≤ 1) :
      (f + g).totalDegree ≤ 1 := (totalDegree_add _ _).trans (max_le hf hg)
  have minus {f g : CP} (hf : f.totalDegree ≤ 1) (hg : g.totalDegree ≤ 1) :
      (f - g).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (max_le hf hg)
  have hz : ∀ i, (splitVars i).totalDegree ≤ 1 := by
    intro i
    have hI := (hk Complex.I (X 1)).trans h₁
    fin_cases i
    · exact plus h₀ hI
    · exact minus h₀ hI
  have hw : ∀ i, (cartVars i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · exact (hk _ _).trans (plus h₀ h₁)
    · exact (hk _ _).trans (minus h₀ h₁)
  refine (deg_linear_sub _ hz p).antisymm ?_
  calc p.totalDegree = _ := congrArg totalDegree (undo_sub p).symm
       _ ≤ _ := deg_linear_sub _ hw (bind₁ splitVars p)
private theorem eval_sub (z : ℂ) (p : CP) :
    eval (fun i => (F96SupportLift.cart z i : ℂ)) (bind₁ splitVars p) = eval ![z,conj z] p := by
  rw [eval, eval₂Hom_bind₁]
  apply congrArg (fun v => eval v p)
  funext i
  fin_cases i
  · change eval _ ((X 0 : CP) + C Complex.I * X 1) = z
    simp only [map_add, map_mul, eval_X, eval_C]
    change (z.re : ℂ) + Complex.I * z.im = z
    rw [mul_comm, Complex.re_add_im]
  · change eval _ ((X 0 : CP) - C Complex.I * X 1) = conj z
    simp only [map_sub, map_mul, eval_X, eval_C]
    change (z.re : ℂ) - Complex.I * z.im = conj z
    apply Complex.ext <;> simp
private def project (L : ℂ →ₗ[ℝ] ℝ) (p : CP) : RP :=
  ∑ t ∈ p.support, monomial t (L (coeff t p))
private theorem project_coeff (L : ℂ →ₗ[ℝ] ℝ) (p : CP) (t : Fin 2 →₀ ℕ) :
    coeff t (project L p) = L (coeff t p) := by
  by_cases ht : t ∈ p.support
  · simp [project, coeff_sum, ht]
  · simp [project, coeff_sum, ht, notMem_support_iff.mp ht]
private theorem project_eval (L : ℂ →ₗ[ℝ] ℝ) (p : CP) (y : Fin 2 → ℝ) :
    eval y (project L p) = L (eval (fun i => (y i : ℂ)) p) := by
  rw [project, map_sum, eval_eq _ p, map_sum]
  apply sum_congr rfl
  intro t _
  rw [eval_monomial]; dsimp only [Finsupp.prod]
  let m : ℝ := ∏ i ∈ t.support, y i ^ t i
  have hcast : (m : ℂ) = ∏ i ∈ t.support, (y i : ℂ) ^ t i := by simp [m]
  rw [← hcast, mul_comm (coeff t p), ← Complex.real_smul, map_smul]
  exact mul_comm _ _
theorem exists_real_support (p : MvPolynomial (Fin 2) ℂ) (hp : p ≠ 0) :
    ∃ F : F96SupportLift.Equation, F ≠ 0 ∧ F.totalDegree = p.totalDegree ∧
      ∀ z : ℂ, eval ![z,conj z] p = 0 → z ∈ F96SupportLift.locus F := by
  let f := bind₁ splitVars p
  have hf : f ≠ 0 := by
    intro h
    exact hp ((undo_sub p).symm.trans ((congrArg (bind₁ cartVars) h).trans (map_zero _)))
  obtain ⟨t, ht, hdeg⟩ := f.support.exists_mem_eq_sup
    (support_nonempty.mpr hf) (fun v => v.sum fun _ e => e)
  have hL : ∃ L : ℂ →ₗ[ℝ] ℝ, L (coeff t f) ≠ 0 := by
    by_cases h : (coeff t f).re = 0
    · refine ⟨Complex.imLm, fun hi => mem_support_iff.mp ht (Complex.ext h hi)⟩
    · exact ⟨Complex.reLm, h⟩
  obtain ⟨L, hLt⟩ := hL
  have htop : t ∈ (project L f).support := mem_support_iff.mpr (by rwa [project_coeff])
  refine ⟨project L f, support_nonempty.mp ⟨_, htop⟩, ?_, ?_⟩
  · apply Eq.trans _ (degree_sub p)
    apply le_antisymm
    · apply Finset.sup_mono (f := fun v : Fin 2 →₀ ℕ => v.sum fun _ e => e)
      intro s hs
      contrapose! hs
      rw [notMem_support_iff, project_coeff, notMem_support_iff.mp hs, map_zero]
    · exact hdeg.trans_le (le_totalDegree htop)
  · intro z hz
    change eval (F96SupportLift.cart z) (project L f) = 0
    rw [project_eval, show eval (fun i => (F96SupportLift.cart z i : ℂ)) f = _ from eval_sub z p,
      hz, map_zero]
theorem a_support_power {dec : DecidableEq (Pt ℂ)} {H C d m j : ℕ}
    (hpow : F96SupportLift.OnePower H C d)
    (hord : ∀ q : Q, F96SupportLift.Ordinary (a q) (b q) (c q) q.val)
    (T : Finset Q) (ha : (T.image (P).a).card ≤ m) (hb : (T.image (P).b).card ≤ m)
    (hc : (T.image (P).c).card ≤ m) (hlarge : C * (j+1)^d ≤ m) :
    ∀ p : MvPolynomial (Fin 2) ℂ, p ≠ 0 → p.totalDegree ≤ H →
      j * (T.filter fun e => eval ![((P).a e).1, ((P).a e).2] p = 0).card ≤ m^2 := by
  intro p hp hd
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  obtain ⟨F, hF, hdeg, onF⟩ := exists_real_support p hp
  let S := T.filter fun e => eval ![a e,conj (a e)] p = 0
  let Q' : Finset ℂ := S.map (Function.Embedding.subtype _)
  let back (z : Q') : Q := ⟨z.val, S.property_of_mem_map_subtype z.property⟩
  have hback (z : Q') : back z ∈ S :=
    (mem_map' (Function.Embedding.subtype _) (a := back z)).mp z.property
  have cap (f : Q → ℂ) : (univ.image (f ∘ back)).card ≤ (T.image f).card := by
    apply card_le_card
    intro w hw
    obtain ⟨z, _, rfl⟩ := mem_image.mp hw
    exact mem_image_of_mem f ((mem_filter.mp (hback z)).1)
  have honest (z : Q') : F96SupportLift.Ordinary (b (back z)) (a (back z)) (c (back z)) z.val := by
    obtain ⟨⟨hab, hac, hbc⟩, hqa, hqb, hqc⟩ := hord (back z)
    exact ⟨⟨hab.symm, hbc, hac⟩, hqb, hqa, hqc⟩
  have hs := hpow ⟨F, hF, hdeg.trans_le hd⟩ Q' (b ∘ back) (a ∘ back) (c ∘ back) m j hj hlarge
    ((cap b).trans ((b_card T).symm.trans_le hb)) ((cap a).trans ((a_card T).symm.trans_le ha))
    ((cap c).trans ((c_card T).symm.trans_le hc)) honest
    (fun z => ⟨Set.mem_univ _, onF _ (mem_filter.mp (hback z)).2, Set.mem_univ _⟩)
  change j * S.card ≤ m^2
  simpa only [Q', card_map] using hs
end Erdos104.TwinPhysical
