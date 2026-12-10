import Submission.Heavy
import Submission.WalkTools

/-!
# Dense families of light paths

At length `m` we first require injectivity and membership of all specified shorter
pieces in their light families. The loss from a missing piece is controlled by
extending that piece at both ends. For `m ≤ k`, we then remove the heavy paths.
The error tolerances are chosen backwards, before the host graph is given.
-/

namespace E571
open Finset SimpleGraph
open scoped Classical

/-- A light family at a single length, with reciprocal error tolerance `E`.
The error is measured among *all* walks, not just among simple paths. -/
structure LightPathSet {V : Type} [Fintype V] (G : SimpleGraph V) (i d D E : ℕ)
    (B : Finset (Word V i)) : Prop where
  simple : ∀ p ∈ B, WalkWord G p ∧ Function.Injective p
  loss : E * ((walks G i) \ B).card ≤ Fintype.card V * d^i
  multiplicity : ∀ x y : V, (B.filter fun w => w 0 = x ∧ w (Fin.last i) = y).card ≤ D

namespace CleanPathTools

private theorem mem_walks {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    {p : Word V m} : p ∈ walks G m ↔ WalkWord G p := by simp [walks]

/-- Allow for the two sources of loss, the number of positions, and the extra
factor `K` at each extension step. This also works as a degree threshold. -/
private def budget (K m E : ℕ) : ℕ := 2 * E * (m+1)^2 * K^m

private theorem budget_pos {K E : ℕ} (hK : 0 < K) (hE : 0 < E) (m : ℕ) :
    0 < budget K m E := by unfold budget; positivity

private theorem le_budget {K : ℕ} (hK : 0 < K) (m E : ℕ) : E ≤ budget K m E := by
  calc
    E ≤ 2 * E := by omega
    _ ≤ 2 * E * (m+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hK m)

private theorem two_losses {α : Type} [DecidableEq α] {A B S : Finset α} {E mass : ℕ}
    (hs : S ⊆ A ∪ B) (ha : 2*E*A.card ≤ mass) (hb : 2*E*B.card ≤ mass) :
    E*S.card ≤ mass := by
  calc
    _ ≤ E*(A.card+B.card) := Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_union_le _ _))
    _ ≤ mass := by rw [Nat.mul_add]; rw [Nat.mul_assoc] at ha hb; omega

/-- Union bound in reciprocal-error form, without dividing by the host order. -/
private theorem family_loss {ι α : Type} [Fintype ι] [DecidableEq α] (C : ι → Finset α) {T N mass : ℕ}
    (hN : Fintype.card ι ≤ N) (hpos : 0 < T*N) (h : ∀ i, T*N*(C i).card ≤ mass) :
    T*(univ.biUnion C).card ≤ mass := by
  have hdiv (i : ι) : (C i).card ≤ mass/(T*N) :=
    (Nat.le_div_iff_mul_le hpos).mpr (by simpa only [Nat.mul_comm (C i).card] using h i)
  calc
    _ ≤ T*∑ i, (C i).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ T*∑ _i : ι, mass/(T*N) := Nat.mul_le_mul_left _ (sum_le_sum fun i _ => hdiv i)
    _ = T*(Fintype.card ι*(mass/(T*N))) := by simp
    _ ≤ T*(N*(mass/(T*N))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hN)
    _ = (T*N)*(mass/(T*N)) := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_div_le ..

/-- Candidates of length `m` are tested only on positive-length pieces up to `b`. -/
private noncomputable def candidates {V : Type} [Fintype V] (G : SimpleGraph V) (m b : ℕ)
    (B : (l : ℕ) → Finset (Word V l)) : Finset (Word V m) :=
  (walks G m).filter fun p => Function.Injective p ∧
    ∀ (l o : ℕ), 0 < l → l ≤ b → (h : o+l ≤ m) → piece p o l h ∈ B l

private theorem candidates_simple {V : Type} [Fintype V] {G : SimpleGraph V} {m b : ℕ}
    {B : (l : ℕ) → Finset (Word V l)} {p : Word V m} (hp : p ∈ candidates G m b B) :
    WalkWord G p ∧ Function.Injective p := by
  obtain ⟨hw, hi, _⟩ := mem_filter.mp hp
  exact ⟨mem_walks.mp hw, hi⟩

private theorem candidates_bound {V : Type} [Fintype V] {G : SimpleGraph V} {m b : ℕ}
    {B : (l : ℕ) → Finset (Word V l)} {l o : ℕ} (hl : 0 < l) (hb : l ≤ b)
    (h : o+l ≤ m) (x y : V) :
    (((candidates G m b B).image fun p => piece p o l h).filter
      (fun w => w 0 = x ∧ w (Fin.last l) = y)).card ≤
    ((B l).filter fun w => w 0 = x ∧ w (Fin.last l) = y).card := by
  apply card_le_card (filter_subset_filter _ ?_)
  intro w hw
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
  exact (mem_filter.mp hp).2.2 l o hl hb h

/-- Discarding repeated-vertex walks and all extensions of missing light pieces
costs at most `1/E` of the natural scale `|V| * d^m`. -/
private theorem candidates_loss {V : Type} [Fintype V] (G : SimpleGraph V) {K d m b E : ℕ}
    (hm : 0 < m) (hK : 0 < K) (hE : 0 < E) (hd : budget K m E ≤ d)
    (hdeg : ∀ x, G.degree x ≤ K*d) (B : (l : ℕ) → Finset (Word V l))
    (hB : ∀ l, 0 < l → l ≤ b → budget K m E * ((walks G l) \ B l).card ≤ Fintype.card V * d^l) :
    E * ((walks G m) \ candidates G m b B).card ≤ Fintype.card V * d^m := by
  let I := {q : Fin (m+1) × Fin (m+1) //
    0 < q.2.val ∧ q.2.val ≤ b ∧ q.1.val + q.2.val ≤ m}
  let S (l : ℕ) := (walks G l) \ B l
  let C (q : I) := (walks G m).filter fun p => piece p q.val.1 q.val.2 q.prop.2.2 ∈ S q.val.2
  let R := (walks G m).filter (fun p => ¬ Function.Injective p)
  have hcover : (walks G m) \ candidates G m b B ⊆ R ∪ univ.biUnion C := by
    intro p hp
    obtain ⟨hw, hn⟩ := mem_sdiff.mp hp
    apply mem_union.mpr
    by_cases hi : Function.Injective p
    · right
      by_contra hout
      apply hn
      refine mem_filter.mpr ⟨hw, hi, ?_⟩
      intro l o hl hb hol
      by_contra hmem
      let q : I := ⟨(⟨o, by omega⟩, ⟨l, by omega⟩), hl, hb, hol⟩
      apply hout
      refine mem_biUnion.mpr ⟨q, mem_univ _, mem_filter.mpr ⟨hw, mem_sdiff.mpr ⟨?_, hmem⟩⟩⟩
      exact mem_walks.mpr (walk_piece (mem_walks.mp hw))
    · exact Or.inl (mem_filter.mpr ⟨hw, hi⟩)
  apply two_losses hcover
  · calc
      2*E*R.card ≤ 2*E*((m+1)^2*Fintype.card V*(K*d)^(m-1)) :=
        Nat.mul_le_mul_left _ (noninjective_walks_le G hdeg m)
      _ = (2*E*(m+1)^2*K^(m-1)) * (Fintype.card V*d^(m-1)) := by rw [mul_pow]; ring
      _ ≤ d * (Fintype.card V*d^(m-1)) := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK (Nat.sub_le m 1))).trans hd)
      _ = Fintype.card V * (d^(m-1)*d) := by ac_rfl
      _ = _ := by rw [← pow_succ, show m-1+1 = m by omega]
  · have hI : Fintype.card I ≤ (m+1)^2 := by
      simpa [I, pow_two] using (Fintype.card_subtype_le
        (fun q : Fin (m+1) × Fin (m+1) => 0 < q.2.val ∧ q.2.val ≤ b ∧ q.1.val + q.2.val ≤ m))
    apply family_loss (T := 2*E) C hI (by positivity)
    intro q
    let l := q.val.2.val
    have hlm : l ≤ m := Nat.le_of_lt_succ q.val.2.isLt
    calc
      2*E*(m+1)^2*(C q).card ≤ 2*E*(m+1)^2*((S l).card*(K*d)^(m-l)) :=
        Nat.mul_le_mul_left _ (piece_extensions_le G hdeg _ _ q.prop.2.2 (S l))
      _ = (2*E*(m+1)^2*K^(m-l)*(S l).card) * d^(m-l) := by rw [mul_pow]; ring
      _ ≤ (budget K m E*(S l).card) * d^(m-l) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK (Nat.sub_le m l))))
      _ ≤ (Fintype.card V*d^l) * d^(m-l) := Nat.mul_le_mul_right _ (hB l q.prop.1 q.prop.2.1)
      _ = _ := by rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hlm]

/-- A word of length zero or one is determined by its ends. -/
private theorem short_bound {V : Type} {j : ℕ} (hj : j ≤ 1) (A : Finset (Word V j)) (x y : V) :
    (A.filter fun p => p 0 = x ∧ p (Fin.last j) = y).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨_, hp0, hpe⟩ := mem_filter.mp hp
  obtain ⟨_, hq0, hqe⟩ := mem_filter.mp hq
  funext i
  have hor : i.val = 0 ∨ i.val = j := by have := i.isLt; omega
  rcases hor with hi | hi
  · rw [show i = 0 from Fin.ext (by simpa only [Fin.val_zero] using hi)]
    exact hp0.trans hq0.symm
  · rw [show i = Fin.last j from Fin.ext hi]
    exact hpe.trans hqe.symm

/-- At short lengths no path is heavy for threshold two. At all other stages
we invoke the heavy-path sparsity theorem. -/
private theorem heavy_threshold {k t j D K E : ℕ} (hjk : j ≤ k) (ht : 0 < t)
    (hK : 0 < K) (hE : 0 < E) (hD : 0 < D) :
    ∃ L d0 : ℕ, 0 < L ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ),
      d0 ≤ d → (∀ x, G.degree x ≤ K*d) → ∀ A : Finset (Word V j),
      Prepared G j D A → ¬ Full G k t → E * (heavy A L).card ≤ Fintype.card V * d^j := by
  by_cases hj : 2 ≤ j
  · exact heavy_sparse hj hjk ht hK hE hD
  · refine ⟨2, 0, by decide, ?_⟩
    intro V _ G d _ _ A _ _
    have he : heavy A 2 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h₁ := short_bound (by omega : j ≤ 1) A (p 0) (p (Fin.last j))
      exact (by omega : ¬ 2 ≤ (A.filter fun w => w 0 = p 0 ∧
        w (Fin.last j) = p (Fin.last j)).card) (mem_filter.mp hp).2
    simp [he]

private theorem light_bound {V : Type} {j : ℕ} (A : Finset (Word V j)) (L : ℕ) (x y : V) :
    ((A \ heavy A L).filter fun w => w 0 = x ∧ w (Fin.last j) = y).card ≤ L := by
  let f := fun w : Word V j => w 0 = x ∧ w (Fin.last j) = y
  change ((A \ heavy A L).filter f).card ≤ L
  by_cases hn : ((A \ heavy A L).filter f).Nonempty
  · obtain ⟨p, hp⟩ := hn
    obtain ⟨hpB, hp0, hpe⟩ := mem_filter.mp hp
    obtain ⟨hpA, hnh⟩ := mem_sdiff.mp hpB
    have hlt : (A.filter f).card < L := by
      by_contra! hge
      apply hnh
      refine mem_filter.mpr ⟨hpA, ?_⟩
      simpa only [f, hp0, hpe] using hge
    exact (card_le_card (filter_subset_filter f sdiff_subset)).trans hlt.le
  · rw [not_nonempty_iff_eq_empty.mp hn]; simp

end CleanPathTools
open CleanPathTools

/-- Uniformly in the host, there are simultaneous light families of all lengths
`i ≤ b ≤ k` whose complements among walks have size at most `|V| * d^i / E`. -/
theorem light_path_sets {k t K : ℕ} (ht : 0 < t) (hK : 0 < K) {b E : ℕ} (hb : b ≤ k)
    (hE : 0 < E) : ∃ D d0 : ℕ, 0 < D ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ),
      d0 ≤ d → (∀ x, G.degree x ≤ K*d) → ¬ Full G k t →
      ∃ B : (i : ℕ) → Finset (Word V i), ∀ i ≤ b, LightPathSet G i d D E (B i) := by
  induction b generalizing E with
  | zero =>
    refine ⟨1, 0, by decide, ?_⟩
    intro V _ G d _ _ _
    refine ⟨walks G, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨fun p hp => ⟨mem_walks.mp hp, fun u v _ => Fin.ext (by have := u.isLt; have := v.isLt; omega)⟩, by simp,
      short_bound (by decide) _⟩
  | succ b ih =>
    let E' := budget K (b+1) (2*E)
    have h2E : 0 < 2*E := by positivity
    obtain ⟨D, d₁, hD, hprev⟩ := ih (Nat.le_of_succ_le hb) (E := E') (budget_pos hK h2E _)
    obtain ⟨L, d₂, _, hh⟩ := heavy_threshold hb ht hK h2E hD
    refine ⟨max D L, max (max d₁ d₂) E', hD.trans_le (le_max_left ..), ?_⟩
    intro V _ G d hd hdeg hfree
    obtain ⟨hd₁₂, hd'⟩ := max_le_iff.mp hd
    obtain ⟨hd₁, hd₂⟩ := max_le_iff.mp hd₁₂
    obtain ⟨B, hB⟩ := hprev G d hd₁ hdeg hfree
    let A := candidates G (b+1) b B
    let T := A \ heavy A L
    have hT : T ⊆ A := sdiff_subset
    have hA : Prepared G (b+1) D A := by
      refine ⟨fun _ hp => candidates_simple hp, ?_⟩
      intro l o hl hlt hol x y
      have hlb : l ≤ b := Nat.le_of_lt_succ hlt
      exact (candidates_bound hl hlb hol x y).trans ((hB l hlb).multiplicity x y)
    refine ⟨Function.update B (b+1) T, ?_⟩
    intro i hi
    by_cases heq : i = b+1
    · subst i; rw [Function.update_self]
      refine ⟨fun p hp => hA.1 p (hT hp), ?_, fun x y => (light_bound A L x y).trans (le_max_right ..)⟩
      have hs : A ⊆ walks G (b+1) := filter_subset _ _
      apply two_losses (sdiff_union_sdiff_cancel hs hT).ge
      · exact candidates_loss G (Nat.succ_pos _) hK h2E hd' hdeg B (fun l _ hl => (hB l hl).loss)
      · change 2*E*(A \ (A \ heavy A L)).card ≤ _
        have hcut : A \ (A \ heavy A L) = heavy A L :=
          Finset.sdiff_sdiff_eq_self (filter_subset _ _)
        rw [hcut]
        exact hh G d hd₂ hdeg A hA hfree
    · rw [Function.update_of_ne heq]
      have hold := hB i (by omega)
      have htol : E ≤ E' := (show E ≤ 2*E by omega).trans (le_budget hK _ _)
      exact ⟨hold.simple, (Nat.mul_le_mul_right _ htol).trans hold.loss,
        fun x y => (hold.multiplicity x y).trans (le_max_left ..)⟩

/-- At length `k+2`, retain at least half the walk-count scale while bounding
the multiplicity of every positive-length piece of length at most `k`. -/
theorem clean_paths {k t K : ℕ} (hk : 0 < k) (ht : 0 < t) (hK : 0 < K) :
    ∃ D C d0 : ℕ, 0 < C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ),
      d0 ≤ d → (∀ x, d ≤ G.degree x ∧ G.degree x ≤ K*d) → ¬Full G k t →
      ∃ A : Finset (Word V (k+2)), (∀ p ∈ A, WalkWord G p ∧ Function.Injective p) ∧
        Fintype.card V * d^(k+2) ≤ C*A.card ∧
        ∀ (len offset : ℕ) (_ : 0 < len) (_ : len ≤ k) (h : offset+len ≤ k+2) (x y : V),
          ((A.image (fun p => piece p offset len h)).filter
            (fun w => w 0 = x ∧ w (Fin.last len) = y)).card ≤ D := by
  let E := budget K (k+2) 2
  obtain ⟨D, d₁, _, hlight⟩ := light_path_sets ht hK (b := k) (E := E) le_rfl (budget_pos hK (by decide) _)
  refine ⟨D, 2, max d₁ E, by decide, ?_⟩
  intro V _ G d hd hreg hfree
  obtain ⟨hd₁, hdE⟩ := max_le_iff.mp hd
  have hu (x : V) : G.degree x ≤ K*d := (hreg x).2
  obtain ⟨B, hB⟩ := hlight G d hd₁ hu hfree
  let A := candidates G (k+2) k B
  refine ⟨A, fun _ hp => candidates_simple hp, ?_, ?_⟩
  · have hloss : 2*((walks G (k+2)) \ A).card ≤ Fintype.card V * d^(k+2) :=
      candidates_loss G (hk.trans_le (Nat.le_add_right k 2)) hK (by decide) hdE hu B
        (fun l _ hl => (hB l hl).loss)
    have hwalk := walk_card_ge G (fun x => (hreg x).1) (k+2)
    have hsize := card_le_card_sdiff_add_card (s := walks G (k+2)) (t := A)
    omega
  · intro l o hl hlk hol x y
    exact (candidates_bound hl hlk hol x y).trans ((hB l hlk).multiplicity x y)

end E571
