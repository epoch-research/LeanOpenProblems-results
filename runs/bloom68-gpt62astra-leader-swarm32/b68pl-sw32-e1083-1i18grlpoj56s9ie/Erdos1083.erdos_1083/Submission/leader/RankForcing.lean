import Mathlib

/-! # Hereditary rank forcing and sparse graphs

In any ordering, a vertex with more than `b` earlier neighbors has zero rank
increment. Randomly order a finite set. The position of a given vertex among
itself and its neighbors is uniform. A hereditary lower bound on ranks then
gives a degeneracy bound, hence an edge bound. No independence assumption
on the relative orders of different neighborhoods is needed.
-/
namespace Erdos1083.RankForcing

noncomputable section
open Finset

variable {α : Type*} [DecidableEq α]

private def before (s : Finset α) (o : α → ℕ) (x : α) : Finset α :=
  s.filter fun y => o y < o x

omit [DecidableEq α] in
private theorem before_injOn (s : Finset α) {o : α → ℕ} (hi : Function.Injective o) :
    Set.InjOn (fun x => (before s o x).card) s := by
  have hlt {x y : α} (hx : x ∈ s) (h : o x < o y) : (before s o x).card < (before s o y).card := by
    apply card_lt_card
    apply (ssubset_iff_of_subset _).2
    · exact ⟨x,mem_filter.mpr ⟨hx,h⟩,by simp [before]⟩
    · intro z hz
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,hz'.trans h⟩
  intro x hx y hy he
  exact hi (le_antisymm (not_lt.mp (fun h => (hlt hy h).ne' he))
    (not_lt.mp (fun h => (hlt hx h).ne he)))

omit [DecidableEq α] in
private theorem few_early (s : Finset α) {o : α → ℕ} (hi : Function.Injective o) (b : ℕ) :
    (s.filter fun x => (before s o x).card ≤ b).card ≤ b+1 := by
  rw [← card_range (b+1)]
  refine card_le_card_of_injOn _ (fun x h => mem_range.mpr <| Nat.lt_succ_of_le (mem_filter.mp h).2) ?_
  exact (before_injOn s hi).mono (filter_subset _ _)

private theorem mem_swap_iff {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s) (z : α) :
    (Equiv.swap x y) z ∈ s ↔ z ∈ s := by
  by_cases e : z = x
  · simp [e,hx,hy]
  by_cases e' : z = y
  · simp [e',hx,hy]
  rw [Equiv.swap_apply_of_ne_of_ne e e']

variable [Fintype α]

private abbrev Orders (α : Type*) := Equiv.Perm α
private noncomputable def idx (α : Type*) [Fintype α] (v : α) : ℕ := (Fintype.equivFin α v).val
private def ord (π : Orders α) (v : α) : ℕ := idx α (π v)
omit [DecidableEq α] in
private theorem ord_inj (π : Orders α) : Function.Injective (ord π) := by
  intro a b h
  exact π.injective ((Fintype.equivFin α).injective (Fin.ext h))

private noncomputable def good (s : Finset α) (b : ℕ) (z : α) : Finset (Orders α) :=
  univ.filter (fun π => (before s (ord π) z).card ≤ b)

private theorem good_card_const {s : Finset α} (b : ℕ) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    (good s b x).card = (good s b y).card := by
  classical
  refine card_equiv (Equiv.mulRight (Equiv.swap x y)) (fun π => ?_)
  have h : (before s (ord π) x).card = (before s (ord (π * Equiv.swap x y)) y).card := by
    apply card_equiv (Equiv.swap x y)
    intro z
    simp only [before,mem_filter,ord,Equiv.Perm.mul_apply,Equiv.swap_apply_self,
      Equiv.swap_apply_right,mem_swap_iff hx hy]
    exact mem_filter
  change π ∈ good s b x ↔ π * Equiv.swap x y ∈ good s b y
  simp only [good,mem_filter,mem_univ,true_and,h]

/-- The position of `x` in a random ordering of `s` is uniform. We only need
this one-sided (division-free) counting bound, including the case `b >= #s`. -/
private theorem good_card_mul {s : Finset α} (b : ℕ) {x : α} (hx : x ∈ s) :
    (good s b x).card * s.card ≤ Fintype.card (Orders α) * (b+1) := by
  classical
  calc
    _ = ∑ y ∈ s, (good s b y).card := by
      rw [mul_comm]; exact (sum_const_nat fun y hy => good_card_const b hy hx).symm
    _ = ∑ π : Orders α, (s.filter fun y => (before s (ord π) y).card ≤ b).card := by
      simp only [good,card_filter]; exact sum_comm
    _ ≤ ∑ _π : Orders α, (b+1) := sum_le_sum fun π _ => few_early s (ord_inj π) b
    _ = _ := by simp

variable (R : α → α → Prop) [DecidableRel R]
/-- The degree in an induced relation on `s`. -/
def deg (s : Finset α) (x : α) : ℕ := (s.filter <| R x).card

omit [Fintype α] in
/-- In a fixed ordering, rank only increases at vertices with at most `b`
earlier neighbors. No monotonicity or submodularity assumptions are needed. -/
private theorem rank_le_early {ρ : Finset α → ℕ} {U : Finset α} {q b : ℕ} (h0 : ρ ∅ = 0)
    (hstep : ∀ s ⊆ U, ∀ x ∈ U, x ∉ s → ρ (insert x s) ≤ ρ s + if deg R s x ≤ b then q else 0)
    {o : α → ℕ} (ho : Function.Injective o) :
    ∀ s ⊆ U, ρ s ≤ ∑ y ∈ s, if deg R (before s o y) y ≤ b then q else 0 := by
  classical
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp [h0]
    obtain ⟨x,hx,hm⟩ := exists_max_image s o hne
    let t := s.erase x
    have ht : t ⊆ s := erase_subset ..
    have hxt : x ∉ t := by simp [t]
    have heq : before s o x = t := by
      ext y
      constructor
      · intro h
        obtain ⟨hy,h⟩ := mem_filter.mp h
        exact mem_erase.mpr ⟨fun he => (he ▸ h).false,hy⟩
      · intro h
        obtain ⟨hn,hy⟩ := mem_erase.mp h
        exact mem_filter.mpr ⟨hy,lt_of_le_of_ne (hm _ hy) (fun e => hn (ho e))⟩
    have heq' (y : α) (hy : y ∈ t) : before t o y = before s o y := by
      ext z
      have hm' := hm y (ht hy)
      constructor
      · exact fun h => mem_filter.mpr ⟨ht (mem_filter.mp h).1,(mem_filter.mp h).2⟩
      · intro h
        obtain ⟨hz,hz'⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => (not_lt_of_ge hm') (e ▸ hz'), hz⟩,hz'⟩
    have hi := ih t (erase_ssubset hx) (ht.trans hs)
    have hsu := hstep t (ht.trans hs) x (hs hx) hxt
    have hρ : ρ s ≤ ρ t + if deg R t x ≤ b then q else 0 := by
      simpa only [t,insert_erase hx] using hsu
    rw [← sum_erase_add _ _ hx,heq]
    refine hρ.trans <| Nat.add_le_add_right (hi.trans_eq ?_) _
    exact sum_congr rfl fun y hy => by rw [heq' y hy]

/-- The hereditary rank bound rules out any induced subgraph of large
minimum degree. Only the single numerical rank function and its one-vertex
forcing law appear in the hypotheses. -/
theorem mindeg_le_of_forcing {ρ : Finset α → ℕ} {U : Finset α} {q b d : ℕ} (h0 : ρ ∅ = 0)
    (hstep : ∀ s ⊆ U, ∀ x ∈ U, x ∉ s → ρ (insert x s) ≤ ρ s + if deg R s x ≤ b then q else 0)
    {s : Finset α} (hs : s ⊆ U) (hd : ∀ x ∈ s, d ≤ deg R s x) :
    ρ s * d ≤ q * s.card * (b+1) := by
  classical
  let M := Fintype.card (Orders α)
  let N (y : α) := insert y (s.filter (R y))
  have heq (π : Orders α) (y : α) : (before (N y) (ord π) y).card = deg R (before s (ord π) y) y := by
    apply congrArg card
    ext x
    by_cases ex : x = y
    · simp [N, before, ex]
    · simp only [N,before,mem_filter,mem_insert,ex,false_or]
      tauto
  have hup (y) (hy : y ∈ s) : (good (N y) b y).card * d ≤ M * (b+1) := by
    have hd' : d ≤ (N y).card := (hd y hy).trans <| card_le_card (subset_insert _ _)
    exact (Nat.mul_le_mul_left _ hd').trans (good_card_mul b (mem_insert_self ..))
  have hsum (y : α) : (∑ π : Orders α, if deg R (before s (ord π) y) y ≤ b then q else 0) =
      (good (N y) b y).card * q := by
    simp only [good,card_filter,heq,sum_mul]
    apply sum_congr rfl
    intro π _
    split <;> simp_all
  have hs' : M*(ρ s * d) ≤ M*(q*s.card*(b+1)) := calc
    _ = (∑ _π : Orders α, ρ s) * d := by simp [M,mul_assoc]
    _ ≤ (∑ π : Orders α, ∑ y ∈ s, if deg R (before s (ord π) y) y ≤ b then q else 0)*d :=
      Nat.mul_le_mul_right _ (sum_le_sum fun π _ => rank_le_early R h0 hstep (ord_inj π) s hs)
    _ = ∑ y ∈ s, q*((good (N y) b y).card*d) := by
      rw [sum_comm,sum_mul]
      apply sum_congr rfl
      intro y _
      rw [hsum]; ring
    _ ≤ ∑ _y ∈ s, q*(M*(b+1)) := sum_le_sum fun y hy => Nat.mul_le_mul_left _ (hup y hy)
    _ = _ := by simp; ring
  exact Nat.le_of_mul_le_mul_left hs' Fintype.card_pos

/-- A symmetric relation with a hereditary forcing rank has a bounded total
degree. The only requirements on `K` and the vertex increments are that
`p > 0`, each vertex contributes at most `q` rank, and `p*K >= q*(b+1)`.
The parameter `b` is the maximum number of neighbors allowed outside the
linear closure defined by the preceding tests. -/
theorem degree_sum_le {ρ : Finset α → ℕ} {U : Finset α} {p q b K : ℕ} (hp : 0 < p)
    (h0 : ρ ∅ = 0) (hstep : ∀ s ⊆ U, ∀ x ∈ U, x ∉ s →
      ρ (insert x s) ≤ ρ s + if deg R s x ≤ b then q else 0)
    (hlow : ∀ s ⊆ U, p*s.card ≤ ρ s) (hK : q*(b+1) ≤ p*K)
    (hsym : ∀ x ∈ U, ∀ y ∈ U, R x y ↔ R y x) :
    ∀ s ⊆ U, ∑ x ∈ s, deg R s x ≤ 2*K*s.card := by
  classical
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    have h : ∃ x ∈ s, deg R s x ≤ K := by
      by_contra! h
      have hv := mindeg_le_of_forcing R h0 hstep hs h
      have hv2 := (Nat.mul_le_mul_right _ (hlow s hs)).trans hv
      have : (p*(K+1))*s.card ≤ (q*(b+1))*s.card := by calc
        _ = p*s.card * (K+1) := by ring
        _ ≤ q*s.card * (b+1) := hv2
        _ = _ := by ring
      have hh := (Nat.le_of_mul_le_mul_right this hne.card_pos).trans hK
      nlinarith
    obtain ⟨x,hx,hdx⟩ := h
    let t := s.erase x
    have ht : t ⊆ s := erase_subset ..
    have he (y : α) : deg R s y = deg R t y + if R y x then 1 else 0 := by
      have hst : s = insert x t := (insert_erase hx).symm
      rw [hst,deg,filter_insert]
      by_cases H : R y x <;> simp [H,deg,t]
    have hh : (∑ y ∈ t, if R y x then 1 else 0) = deg R t x := by
      rw [deg,card_filter]
      apply sum_congr rfl
      intro y hy
      simp only [hsym _ (hs (ht hy)) _ (hs hx)]
    have hdxt : deg R t x ≤ K := (card_le_card (filter_subset_filter _ ht)).trans hdx
    have hcnt : t.card+1 = s.card := card_erase_add_one hx
    calc
      _ = (∑ y ∈ t, deg R s y) + deg R s x := (sum_erase_add _ _ hx).symm
      _ = ((∑ y ∈ t, deg R t y) + deg R t x) + deg R s x := by
        simp_rw [he]; rw [sum_add_distrib,hh]
      _ ≤ (2*K*t.card + K) + K := by gcongr; exact ih t (erase_ssubset hx) (ht.trans hs)
      _ = 2*K*s.card := by rw [← hcnt]; ring

section Linear
variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

/-- Simultaneous restriction to all members of `s`. -/
def joint (l : α → V →ₗ[k] W) (s : Finset α) : V →ₗ[k] (s → W) := LinearMap.pi fun z => l z.val

omit [DecidableEq α] [Fintype α] in
@[simp] theorem joint_apply (l : α → V →ₗ[k] W) (s : Finset α) (f : V) (z : s) :
    joint l s f z = l z.val f := rfl

omit [Fintype α] [DecidableEq α] in
private theorem ker_joint (l : α → V →ₗ[k] W) (s : Finset α) (f : V) :
    f ∈ (joint l s).ker ↔ ∀ z ∈ s, l z f = 0 := by
  rw [LinearMap.mem_ker,funext_iff]; simp

omit [Fintype α] in
private theorem ker_joint_insert (l : α → V →ₗ[k] W) (s : Finset α) (z : α) :
    (joint l (insert z s)).ker = (joint l s).ker ⊓ (l z).ker := by
  ext f
  change f ∈ _ ↔ f ∈ (joint l s).ker ∧ f ∈ (l z).ker
  rw [ker_joint, ker_joint, LinearMap.mem_ker]
  simp only [forall_mem_insert, and_comm]

/-- Linear-map version: a single nonzero restriction on a query label `x`
of a test that vanishes identically on all of `s` must bound the number of
neighbors of `x` in `s`. The high-degree bound follows from this and a
hereditary lower bound on the simultaneous restriction rank. -/
theorem degree_sum_of_linear_forcing [FiniteDimensional k V] (l : α → V →ₗ[k] W) {U : Finset α} {p q b K : ℕ}
    (hp : 0 < p) (hsing : ∀ z ∈ U, Module.finrank k (l z).range ≤ q)
    (hlow : ∀ s ⊆ U, p*s.card ≤ Module.finrank k (joint l s).range)
    (hext : ∀ s ⊆ U, ∀ x ∈ U, x ∉ s → ∀ f : V, (∀ y ∈ s, l y f = 0) → l x f ≠ 0 → deg R s x ≤ b)
    (hK : q*(b+1) ≤ p*K) (hsym : ∀ x ∈ U, ∀ y ∈ U, R x y ↔ R y x) :
    ∀ s ⊆ U, ∑ x ∈ s, deg R s x ≤ 2*K*s.card := by
  classical
  apply degree_sum_le R hp (ρ := fun s => Module.finrank k (joint l s).range) _ _ hlow hK hsym
  · have h : joint l ∅ = 0 := by ext f ⟨z,h⟩; exact (notMem_empty _ h).elim
    simp [h]
  · intro s hs x hx hxs
    have h1 := (joint l (insert x s)).finrank_range_add_finrank_ker
    rw [ker_joint_insert] at h1
    have h2 := (joint l s).finrank_range_add_finrank_ker
    have h3 := (l x).finrank_range_add_finrank_ker
    split_ifs with h
    · have h4 := Submodule.finrank_sup_add_finrank_inf_eq (joint l s).ker (l x).ker
      have h5 := Submodule.finrank_le ((joint l s).ker ⊔ (l x).ker)
      have h6 := hsing x hx
      omega
    · have hh : (joint l s).ker ≤ (l x).ker := by
        intro f hf
        by_contra h'
        exact h (hext s hs x hx hxs f ((ker_joint ..).mp hf) h')
      rw [inf_eq_left.mpr hh] at h1
      omega
end Linear
end
end Erdos1083.RankForcing
