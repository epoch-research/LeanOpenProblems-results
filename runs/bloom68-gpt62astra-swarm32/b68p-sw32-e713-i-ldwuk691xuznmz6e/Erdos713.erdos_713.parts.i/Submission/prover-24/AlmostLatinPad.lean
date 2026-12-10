import Submission.AlmostLatin
/-! # Padding the three coordinate classes of a clean graph table -/

noncomputable section
open Finset Function
open scoped BigOperators Classical
namespace Erdos713.AlmostLatin

/-- Extend a set of triples in `[d]^3` with injective pair projections to a family of
permutations, marking the genuinely present entries. Index 2 is the label (permutation),
0 the source and 1 the target. Entries outside the marked domains are arbitrary. -/
structure Padded {T : Type*} [Fintype T] (d : ℕ) (v : Fin 3 → T → Fin d) where
  f : Fin d → Equiv.Perm (Fin d)
  A : Fin d → Finset (Fin d)
  /-- Existence of a valid source-label cell, in terms of its realized triple. -/
  mem_iff (i x) : x ∈ A i ↔ ∃ t, v 2 t = i ∧ v 0 t = x
  act (t) : f (v 2 t) (v 0 t) = v 1 t
  /-- On their marked domains, the permutations form disjoint matchings. -/
  latin {i j x} : x ∈ A i → x ∈ A j → f i x = f j x → i = j
  /-- Number of valid label-source cells counted with no multiplicity loss. -/
  count : ∑ i, (A i).card = Fintype.card T

namespace Padded

variable {T : Type*} [Fintype T] {d : ℕ} {v : Fin 3 → T → Fin d}

lemma holes_add (B : Padded d v) : (∑ i, (B.A i)ᶜ.card) + Fintype.card T = d^2 := by
  rw [← B.count, ← sum_add_distrib]
  simp [sq]

lemma holes (B : Padded d v) : (∑ i, (B.A i)ᶜ.card) = d^2 - Fintype.card T :=
  Nat.eq_sub_of_add_eq B.holes_add

lemma realize_entry (B : Padded d v) (i x) (h : x ∈ B.A i) :
    ∃ t, v 2 t = i ∧ v 0 t = x ∧ v 1 t = B.f i x := by
  obtain ⟨t,rfl,rfl⟩ := (B.mem_iff ..).mp h
  exact ⟨t,rfl,rfl,(B.act t).symm⟩

/-- The completion exists for every three-way linear table, including the empty table. -/
theorem exists_padded (v : Fin 3 → T → Fin d)
    (hv : ∀ i j, i ≠ j → Injective (fun t ↦ (v i t, v j t))) :
    Nonempty (Padded d v) := by
  let S (i : Fin d) := univ.filter (fun t : T ↦ v 2 t = i)
  let A (i : Fin d) := (S i).image (v 0)
  have hi (j : Fin 3) (h : j ≠ 2) (i : Fin d) : Injective (fun t : S i ↦ v j t) := by
    intro t u htu
    apply Subtype.ext (hv j 2 h (Prod.ext htu ?_))
    exact (mem_filter.mp t.property).2.trans (mem_filter.mp u.property).2.symm
  choose f hf using fun i ↦ Equiv.Perm.exists_extending_pair
    (fun t : S i ↦ v 0 t) (fun t : S i ↦ v 1 t) (hi 0 (by decide) i) (hi 1 (by decide) i)
  have hm (i x) : x ∈ A i ↔ ∃ t, v 2 t = i ∧ v 0 t = x := by simp [A,S]
  have ha (t) : f (v 2 t) (v 0 t) = v 1 t := hf _ ⟨t, by simp [S]⟩
  have hc (i) : (A i).card = (S i).card := by
    apply card_image_iff.mpr
    intro t ht u hu htu
    exact congrArg Subtype.val (hi 0 (by decide) i (a₁:=⟨t,ht⟩) (a₂:=⟨u,hu⟩) htu)
  refine ⟨f,A,hm,ha,?_,?_⟩
  · intro i j x hix hjx he
    obtain ⟨t,rfl,rfl⟩ := (hm ..).mp hix
    obtain ⟨u,rfl,hu⟩ := (hm ..).mp hjx
    apply congrArg (v 2) (hv 0 1 (by decide) (Prod.ext hu.symm ?_))
    exact (ha t).symm.trans (he.trans (by rw [← hu,ha]))
  · simp only [hc]
    simpa only [S,card_univ] using (card_eq_sum_card_fiberwise (f:=v 2) (s:=univ) (t:=univ) (fun _ _ ↦ mem_univ _)).symm

end Padded

/-- Embed one whole coordinate class, consistently across rows. -/
def code {A : Type*} (s : Finset A) {d : ℕ} (h : s.card ≤ d) : s ↪ Fin d :=
  (Fintype.equivFin s).toEmbedding.trans (Fin.castLEEmb (by simpa using h))

variable {P L : Type*} [Fintype P] [Fintype L] [Nonempty L] {R : P → L → Prop}
variable {o : P} {f : Triple L} {U : Finset (Row P L)} (hU : U ⊆ table R o f)

/-- Coordinate coding for a (possibly thinned) table of triples in the same frame. -/
def coded {d} (h : ∀ i, (coords R o (vec f i)).card ≤ d) : Fin 3 → U → Fin d :=
  fun i t ↦ code _ (h i) ⟨vec t.1.2 i, entry_coords (hU t.property) i⟩

lemma coded_eq_iff {d} (h : ∀ i, (coords R o (vec f i)).card ≤ d) (i) {t t' : U} :
    coded hU h i t = coded hU h i t' ↔ vec t.1.2 i = vec t'.1.2 i := by
  exact (code _ (h i)).injective.eq_iff.trans Subtype.ext_iff

/-- A row and label, a column and label, or a row and column determine the whole row. -/
lemma coded_pair_inj {d} (h : ∀ i, (coords R o (vec f i)).card ≤ d) (i j) (hne : i ≠ j) :
    Injective (fun t ↦ (coded hU h i t, coded hU h j t)) := by
  intro t t' htc
  apply Subtype.ext (pair_inj R o f hne (hU t.property) (hU t'.property) ?_)
  exact Prod.ext ((coded_eq_iff hU h i).mp (congrArg Prod.fst htc))
    ((coded_eq_iff hU h j).mp (congrArg Prod.snd htc))

/-- Actual padded permutations realizing any subtable of the extracted frame. -/
def padding {d} (h : ∀ i, (coords R o (vec f i)).card ≤ d) : Padded d (coded hU h) :=
  (Padded.exists_padded _ (coded_pair_inj hU h)).some

lemma padding_holes {d} (h : ∀ i, (coords R o (vec f i)).card ≤ d) :
    (∑ i, ((padding hU h).A i)ᶜ.card) + U.card = d^2 := by simpa using (padding hU h).holes_add

/-- A version of `exists_table` with a single relative error bound. If `q` is the square
root of `N`, the variation in the uniform degree cap, edge density, bad pair count and bad
wedge mass can all be absorbed by a constant multiple of the common error `η`. -/
theorem exists_table_dense [Nonempty P] (R : P → L → Prop) {N d : ℕ} {q η : ℝ}
    (hP : Fintype.card P = N) (hL : Fintype.card L = N)
    (hp : ∀ x, (nh R x).card ≤ d) (hl : ∀ c, (nh (flip R) c).card ≤ d)
    (hq : 0 < q) (hN : q^2 = N) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hd : q ≤ d) (hd' : (d:ℝ) ≤ (1+η)*q)
    (he : (1-η)*N*q ≤ (∑ c, (nh (flip R) c).card : ℕ))
    (hdf : (defects R:ℝ) ≤ η*N^2) (htP : (tail R:ℝ) ≤ η*N^2)
    (htL : (tail (flip R):ℝ) ≤ η*N^2) :
    ∃ (o:P) (f:Triple L), (1-18*η)*(d:ℝ)^2 ≤ (table R o f).card := by
  obtain ⟨o,f,h⟩ := exists_table R hP hL hp hl
  let e : ℕ := ∑ c, (nh (flip R) c).card
  change (1-η)*N*q ≤ (e : ℝ) at he
  have he' : e ≤ N*d := (sum_le_sum (fun c _ ↦ hl c)).trans_eq (by simp [hL])
  have hden : 0 < (N:ℝ)*d^3 := by have : (0:ℝ)<N := hN ▸ sq_pos_of_pos hq; have : 0 < (d:ℝ) := hq.trans_le hd; positivity
  unfold loss at h
  change _ ≤ N*d^3*(table R o f).card + (3*d^2*(N*(N*d-e) + d*(defects R + tail (flip R))) + 3*N*d *tail R) at h
  have hcast := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast [Nat.cast_sub he'] at hcast
  have hE : (N:ℝ)*d-e ≤ 2*η*N*d := by
    nlinarith only [he, mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg N : 0≤(N:ℝ)),
      mul_le_mul_of_nonneg_left hd (show 0≤2*η*(N:ℝ) by positivity)]
  have hnd : (N:ℝ) ≤ (d:ℝ)^2 := by rw [← hN]; gcongr
  have hsum : (N:ℝ) ≤ (table R o f).card + 15*η*N := by
    apply le_of_mul_le_mul_right (a:=(N:ℝ)*d^3) _ hden
    have hz := mul_le_mul_of_nonneg_left hE (show 0 ≤ 3*(d:ℝ)^2*N by positivity)
    have hy := mul_le_mul_of_nonneg_left (add_le_add hdf htL) (show 0 ≤ 3*(d:ℝ)^3 by positivity)
    have hx := mul_le_mul_of_nonneg_left htP (show 0 ≤ 3*(N:ℝ)*d by positivity)
    have hw := mul_le_mul_of_nonneg_left hnd (show 0 ≤ 3*η*(N:ℝ)^2*d by positivity)
    nlinarith only [hcast, hz,hy,hx,hw]
  have hsq : (d:ℝ)^2 ≤ (N:ℝ)+3*η*N := by
    have h1 : (d:ℝ)^2 ≤ ((1+η)*q)^2 := by gcongr
    have h2 := mul_le_mul_of_nonneg_right (show η^2 ≤ η by nlinarith only [mul_nonneg hη (sub_nonneg.mpr hη')]) (sq_nonneg q)
    rw [← hN]
    nlinarith only [h1,h2]
  exact ⟨o,f,by nlinarith only [hsum,hsq,mul_le_mul_of_nonneg_left hnd hη]⟩

end Erdos713.AlmostLatin
