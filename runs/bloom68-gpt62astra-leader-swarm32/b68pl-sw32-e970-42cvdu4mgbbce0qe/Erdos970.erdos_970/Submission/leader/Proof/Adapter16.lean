import Submission.Proof.Pattern16
import Submission.Proof.Color16

/-!
# Adapter from a colored tuple estimate to a pattern-histogram estimate

The factor for a repeated cost list `r` is the number of permutations of its
slots fixing that list, possibly larger than one. This exact positive integer
is independent of every mark, sample, prime and row.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Adapter16
open Finset

/-- Number of reorderings of slots invisible to the recorded cost list. -/
def mult (r : List ℕ) : ℕ := r.permutations.count r

lemma mult_pos (r : List ℕ) : 0 < mult r :=
  List.count_pos_iff.mpr (List.mem_permutations.mpr (.refl _))

/-- Weight for the slot whose prescribed cost is given by `r.get i`. -/
def weight (c : P → ℕ) (z : P → ℝ) (r : List ℕ) (i : Fin r.length) (p : P) : ℝ :=
  if c p = r.get i then z p else 0

private lemma shape {P : Type*} (c : P → ℕ) (r : List ℕ) (f : Fin r.length → P) :
    (∀ i, c (f i) = r.get i) ↔ (List.ofFn f).map c = r := by
  rw [List.map_ofFn]
  constructor
  · intro h; rw [show c ∘ f = r.get from funext h, List.ofFn_get]
  · intro h
    have he := List.ofFn_injective (h.trans (List.ofFn_get r).symm)
    intro i; exact congrFun he i

private lemma has_order {P : Type*} {k : ℕ} (s : List P) (h : s.length = k) :
    ∃ f : Fin k → P, List.ofFn f=s := by
  subst k
  exact ⟨s.get, List.ofFn_get s⟩

/-- Canonical ambient-order sublist on the elements of `s`. -/
private def narrow [DecidableEq P] (l s : List P) := l.filter (fun p ↦ decide (p∈s))

private lemma narrow_perm [DecidableEq P] {s l : List P}
    (h1 : s.Nodup) (h2 : l.Nodup) (hs : ∀ p ∈ s, p∈l) : (narrow l s).Perm s := by
  apply List.perm_of_nodup_nodup_toFinset_eq (h2.filter _) h1
  ext p
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h ↦ ⟨hs _ h, h⟩⟩

private lemma narrow_restore [DecidableEq P] {x l s : List P} (hl : l.Nodup)
    (hs : s.Sublist l) (he : x.Perm s) : narrow l x = s := by
  have hxs : narrow l x = narrow l s := by
    unfold narrow
    apply List.filter_congr
    intro a _
    simp [he.mem_iff]
  rw [hxs]
  symm
  have hsub : s.Sublist (narrow l s) := List.sublist_filter_iff.mpr
    ⟨s, hs, ((List.filter_eq_self.mpr (by simp)) : s.filter (fun p ↦ decide (p∈s))=s).symm⟩
  exact hsub.eq_of_length (narrow_perm (hs.nodup hl) hl (fun _ h ↦ hs.subset h)).length_eq.symm

private lemma perm_cost (c : P → ℕ) (s : List P) (r : List ℕ) :
    ((s.permutations.filter (fun w ↦ decide (w.map c = r))).length) =
        ((s.map c).permutations).count r := by
  rw [← List.countP_eq_length_filter, ← List.map_permutations, List.count_eq_countP,
      List.countP_map]
  apply List.countP_congr
  intro w _
  simp

/-- Exact conversion: all distinct slotwise choices count each matching sublist
`mult r` times, even with repeated bins or zero weights. `l` enumerates the
ambient finite prime type once in decreasing cost order. -/
theorem ordered_hist [Fintype P] [DecidableEq P] (c : P → ℕ) (z : P → ℝ)
    (l : List P) (r : List ℕ) (hl : l.Nodup) (hfull : ∀ p, p∈l)
    (ho : l.Pairwise (fun p q ↦ c q ≤ c p)) (hr : r.Pairwise (·≥·)) :
    Color16.ordered (weight c z r) = (mult r:ℝ) * Pattern16.hist c z l r := by
  classical
  let good : Finset (Fin r.length → P) := univ.filter
    (fun f ↦ Function.Injective f ∧ (List.ofFn f).map c=r)
  let basket (f : Fin r.length → P) := narrow l (List.ofFn f)
  let W := l.sublists'.toFinset
  have hb (f : Fin r.length → P) : basket f ∈ W :=
    List.mem_toFinset.mpr (List.mem_sublists'.mpr List.filter_sublist)
  have hper {f : Fin r.length → P} (hf : f∈good) : (basket f).Perm (List.ofFn f) :=
    narrow_perm (List.nodup_ofFn_ofInjective (mem_filter.mp hf).2.1) hl (fun _ _ ↦ hfull _)
  have hco : Color16.ordered (weight c z r) = ∑ f ∈ good, (∏ i, z (f i)) := by
    unfold Color16.ordered good
    rw [sum_filter]
    apply sum_congr rfl
    intro f _
    unfold weight
    simp only [prod_ite_zero, mem_univ, forall_true_left, shape]
    split_ifs <;> tauto
  rw [hco, ← sum_fiberwise_of_maps_to (s := good) (t := W) (g := basket) (fun f _ ↦ hb f)]
  unfold Pattern16.hist
  rw [← List.sum_toFinset _ (List.nodup_sublists'.mpr hl), mul_sum]
  apply sum_congr rfl
  intro s hs
  have hsub := List.mem_sublists'.mp (List.mem_toFinset.mp hs)
  let T := good.filter (basket · = s)
  let Z := s.permutations.filter (fun w ↦ decide (w.map c=r))
  have hZ : T.image List.ofFn = Z.toFinset := by
    ext w
    constructor
    · intro hw
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hw
      obtain ⟨hf,eq⟩ := mem_filter.mp hf
      apply List.mem_toFinset.mpr
      exact List.mem_filter.mpr ⟨List.mem_permutations.mpr (eq ▸ (hper hf).symm),
        decide_eq_true (mem_filter.mp hf).2.2⟩
    · intro hw
      obtain ⟨hper',hshape'⟩ := List.mem_filter.mp (List.mem_toFinset.mp hw)
      have hp := List.mem_permutations.mp hper'
      have hshape := of_decide_eq_true hshape'
      obtain ⟨f,rfl⟩ := has_order w (by simpa using congrArg List.length hshape)
      refine mem_image.mpr ⟨f, mem_filter.mpr ⟨?_, narrow_restore hl hsub hp⟩,rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, List.nodup_ofFn.mp (hp.symm.nodup (hsub.nodup hl)), hshape⟩
  have hcount : T.card = ((s.map c).permutations).count r := calc
    T.card = (T.image List.ofFn).card := (card_image_of_injective T List.ofFn_injective).symm
    _ = Z.toFinset.card := congrArg card hZ
    _ = Z.length := List.toFinset_card_of_nodup ((List.nodup_permutations _ (hsub.nodup hl)).filter _)
    _ = _ := perm_cost ..
  have hprod (f : Fin r.length → P) (hf : f∈T) : ∏ i, z (f i) = (s.map z).prod := by
    obtain ⟨hg,he⟩ := mem_filter.mp hf
    have hp := (hper hg).symm.map z
    rw [he, List.map_ofFn] at hp
    simpa only [List.prod_ofFn, Function.comp_apply] using hp.prod_eq
  change (∑ f ∈ T, ∏ i, z (f i)) = _
  rw [sum_congr rfl hprod, sum_const, nsmul_eq_mul, hcount]
  by_cases he : r=s.map c
  · simp [he, mult]
  · have hc0 : ((s.map c).permutations).count r = 0 := by
      apply List.count_eq_zero.mpr
      intro hm
      have hoe : (s.map c).Pairwise (·≥·) := List.pairwise_map.mpr (ho.sublist hsub)
      exact he (List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) hr hoe
        (List.mem_permutations.mp hm))
    simp [hc0, he]


/-- Constant loss in the color decoupling, depending only on the multiplicities
of repeated costs, not on the sizes of the prime bins. -/
noncomputable def factor (r : List ℕ) : ℝ := (r.length:ℝ)^r.length / mult r

theorem hist_rainbow [Fintype P] [DecidableEq P] (c : P → ℕ) (z : P → ℝ)
    (l : List P) (r : List ℕ) [Nonempty (Fin r.length)] (hl : l.Nodup) (hfull : ∀ p,p∈l)
    (ho : l.Pairwise (fun p q ↦ c q ≤ c p)) (hr : r.Pairwise (·≥·)) :
    Pattern16.hist c z l r = factor r * Color16.ave (Color16.rainbow (weight c z r)) := by
  have h := (ordered_hist c z l r hl hfull ho hr).symm.trans
      (Color16.ordered_via_rainbow (weight c z r))
  rw [Fintype.card_fin] at h
  have hm : (mult r:ℝ) ≠ 0 := by exact_mod_cast (mult_pos r).ne'
  unfold factor
  field_simp [hm]
  linarith only [h]

/-- With sparse classes of different costs (including repetitions), the observed
pattern error against its own model has the following genuine centered moment
bound. Coefficients permit signed differences of observed and independent row
statistics, and observations may specify different collections `J x` of terms.
A color-specific estimate at the FULL-bin scale suffices even for empty colors. -/
theorem hist_moment [Fintype P] [DecidableEq P] [Fintype Ω] [Nonempty Ω]
    (c : P → ℕ) (l : List P) (r : List ℕ) [Nonempty (Fin r.length)]
    (hl : l.Nodup) (hfull : ∀p,p∈l) (ho : l.Pairwise (fun p q ↦ c q ≤ c p))
    (hr : r.Pairwise (·≥·)) (J : Ω → Finset ι) (a : Ω → ι → ℝ)
    (v : Ω → ι → P → ℝ) (n : ℕ) (M : ℝ) (h : ∀ χ : P → Fin r.length,
      Color16.ave (fun x ↦ |∑ i ∈ J x, a x i * Color16.rainbow (weight c (v x i) r) χ|^(n+1)) ≤ M) :
    Color16.ave (fun x ↦ |∑ i ∈ J x, a x i * Pattern16.hist c (v x i) l r|^(n+1)) ≤
      (factor r)^(n+1)*M := by
  classical
  let f (x : Ω) (χ : P → Fin r.length) := ∑ i ∈ J x, a x i*Color16.rainbow (weight c (v x i) r) χ
  have hc : 0 ≤ factor r := by unfold factor; positivity
  have he (x : Ω) : (∑ i ∈ J x, a x i * Pattern16.hist c (v x i) l r) =
       factor r * Color16.ave (f x) := by
    simp_rw [hist_rainbow c _ l r hl hfull ho hr]
    unfold Color16.ave f
    rw [sum_comm]
    conv_rhs => rw [sum_div, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum]
    ring
  simp_rw [he, abs_mul, abs_of_nonneg hc, mul_pow]
  unfold Color16.ave
  rw [← mul_sum, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Color16.moment_exchange f n M h) (pow_nonneg hc _)

end Erdos970.Adapter16
