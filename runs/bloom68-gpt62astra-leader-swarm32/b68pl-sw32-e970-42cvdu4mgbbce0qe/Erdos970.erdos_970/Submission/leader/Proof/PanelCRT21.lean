import Submission.Proof.PanelIntervals21

/-! # From complete panel phases to finite ranges of actual CRT starts. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1200000
noncomputable section
open Finset
open scoped BigOperators Classical
namespace Erdos970.Panel21

def prodP : List Bin → ℕ
  | [] => 1
  | b::bs => (prodP bs) * ∏ q, b.p q

@[simp] lemma card_env (bs : List Bin) : Fintype.card (Env bs) = prodP bs := by
  induction bs with
  | nil => exact Fintype.card_unit
  | cons b bs ih =>
    change Fintype.card (Env bs × b.Label) = _
    simp [Bin.Label,prodP,ih,Fintype.card_pi]

/-- Permute each start residue independently; covers all unit affine
changes, and the permutations can be supplied after fixing the tiny core. -/
abbrev Template := (b : Bin) → (q : Fin b.count) → Equiv.Perm (Fin (b.p q))

def labels (π : Template) : (bs : List Bin) → ℕ → Env bs
  | [], _ => ()
  | b::bs, i => (labels π bs i,fun q => π b q (Fin.ofNat _ i))

def Inside (bs : List Bin) : Prop := ∀ b∈bs, Pairwise fun q r => (b.p q).Coprime (b.p r)

lemma coprime_prodP {bs : List Bin} {m:ℕ} (h : ∀ b ∈ bs, ∀ q, m.Coprime (b.p q)) : m.Coprime (prodP bs) := by
  induction bs with
  | nil => exact Nat.coprime_one_right _
  | cons b bs ih =>
    exact (ih (fun c hc => h c (List.mem_cons_of_mem _ hc))).mul_right
      (Nat.Coprime.prod_right fun q _ => h b (List.mem_cons_self ..) q)

lemma modEq_prod {ι : Type*} [DecidableEq ι] {p : ι → ℕ} (hc : Pairwise fun i j => (p i).Coprime (p j))
    {i j : ℕ} {s : Finset ι} (ha : ∀ a∈s, i ≡ j [MOD p a]) : i ≡ j [MOD ∏ a∈s, p a] := by
  induction s using Finset.induction with
  | empty => simpa using (Nat.modEq_one (a:=i) (b:=j))
  | insert a s h ih =>
    have hcop : (p a).Coprime (∏ q∈s, p q) := Nat.Coprime.prod_right fun q hq => hc (ne_of_mem_of_not_mem hq h).symm
    rw [prod_insert h,← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    exact ⟨ha _ (mem_insert_self ..),ih fun q hq => ha _ (mem_insert_of_mem hq)⟩

lemma congr_of_labels {bs : List Bin} {π : Template} {i j : ℕ} (hi : Inside bs) (hs : Separated bs)
    (h : labels π bs i=labels π bs j) : i ≡ j [MOD prodP bs] := by
  induction bs with
  | nil => exact Nat.modEq_one
  | cons b bs ih =>
    obtain ⟨hc,hsep⟩ := List.pairwise_cons.mp hs
    have hcp : (prodP bs).Coprime (∏ q, b.p q) := Nat.Coprime.prod_right fun q _ =>
      (coprime_prodP fun c hmem r => hc c hmem q r).symm
    rw [prodP,←Nat.modEq_and_modEq_iff_modEq_mul hcp]
    have h' := Prod.mk.inj h
    refine ⟨ih (fun c hm => hi c (List.mem_cons_of_mem _ hm)) hsep h'.1, modEq_prod (hi b (List.mem_cons_self ..)) (fun q _ => ?_)⟩
    exact congrArg Fin.val ((π b q).injective (congrFun h'.2 q))

/-- Arbitrary varying base/stride templates and masks are allowed after
freezing the disjoint core period. -/
def sample (c : ℕ) [NeZero c] (bs : List Bin) (π : Fin c → Template) (i : ℕ) : Fin c × Env bs :=
  (Fin.ofNat c i, labels (π (Fin.ofNat c i)) bs i)

lemma congr_of_sample {c : ℕ} [NeZero c] {bs : List Bin} {π : Fin c → Template} {i j : ℕ}
    (hc : ∀ b∈bs, ∀ q, c.Coprime (b.p q)) (hi : Inside bs) (hsep : Separated bs)
    (h : sample c bs π i = sample c bs π j) : i ≡ j [MOD c*prodP bs] := by
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  change Fin.ofNat c i = Fin.ofNat c j at h1
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (coprime_prodP hc)]
  exact ⟨congrArg Fin.val h1, congr_of_labels hi hsep (by simpa only [h1] using h2)⟩

/-- Empirical sums of any nonnegative observable cost at most one extra
period when normalized against the uniform law. -/
lemma period_sum {α : Type*} [Fintype α] [Nonempty α] (M T : ℕ) (hc : M=Fintype.card α)
    (src : ℕ→α) (hinj : ∀ i j, src i = src j → i ≡ j [MOD M])
    (f : α→ℝ) (hf : ∀ x, 0≤f x) : (∑ i∈range T, f (src i)) ≤ ((T:ℝ)+M)*avg f := by
  let cells := fun x => (range T).filter fun i => src i=x
  have hcell (x) : ((cells x).card:ℝ) ≤ 1+T/(M:ℝ) := ap_count (filter_subset _ _) fun i hi j hj =>
    hinj i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have hcount : (0:ℝ) < M := by exact_mod_cast (hc ▸ (Fintype.card_pos (α:=α)))
  calc
    _ = ∑ x, ∑ i∈cells x, f (src i) := (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
    _ ≤ ∑ x, (1+T/(M:ℝ)) * f x := by
      apply sum_le_sum; intro x _
      calc
        _ = ∑ _i∈cells x, f x := sum_congr rfl (fun i hi => congrArg _ (mem_filter.mp hi).2)
        _ = _ := by simp only [sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcell x) (hf _)
    _ = _ := by unfold avg; rw [← mul_sum, ←hc]; field_simp; ring

lemma sampled_sum {c : ℕ} [NeZero c] {bs : List Bin} (π : Fin c → Template)
    (hc : ∀ b∈bs, ∀ q, c.Coprime (b.p q)) (hi : Inside bs) (hsep : Separated bs) (T : ℕ)
    (f : Fin c × Env bs → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ i∈range T, f (sample c bs π i) ≤ (T+(c*prodP bs:ℕ):ℝ)*avg (fun x => avg (fun z => f (x,z))) := by
  rw [← avg_prod, Nat.cast_mul]
  exact_mod_cast period_sum (c*prodP bs) T (by simp) _ (fun _ _ => congr_of_sample hc hi hsep) f hf

end Erdos970.Panel21
