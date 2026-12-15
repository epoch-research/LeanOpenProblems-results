import Submission.C4Complete

/-!
# The sharp K₂,₃ extremal asymptotic

For the non-induced complete bipartite graph K₂,₃, the extremal number is
asymptotic to `(1 / √2) * n^(3/2)`. The upper bound counts length-two paths.
The lower bound uses the graph of nonzero field vectors modulo sign, joined
when their dot product is ±1, with loops deleted. Exact vertex and degree
counts and the common-neighbor bound are proved for every finite field of odd
characteristic. The unconditional relative prime gaps from `C4Complete`
interpolate the construction to every `n`.

The five-vertex relabeling is explicitly shown to be bipartite, cyclic, and
to have six edges. This development does not import the problem specification.
-/

open Filter SimpleGraph Finset
open scoped BigOperators Topology Classical

namespace K23Investigation

abbrev K23 : SimpleGraph (Fin 2 ⊕ Fin 3) := completeBipartiteGraph (Fin 2) (Fin 3)

/-- Two distinct vertices with three distinct common neighbors span K₂,₃. -/
theorem copy_of_three_common {V : Type*} (G : SimpleGraph V)
    {a b x y z : V} (hab : a ≠ b) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hax : G.Adj a x) (hay : G.Adj a y) (haz : G.Adj a z)
    (hbx : G.Adj b x) (hby : G.Adj b y) (hbz : G.Adj b z) : Nonempty (K23.Copy G) := by
  classical
  refine ⟨SimpleGraph.Copy.completeBipartiteGraph ({a, b} : Finset V)
    ({x, y, z} : Finset V) ?_ ?_ ?_⟩
  · simp [hab]
  · simp [hxy, hxz, hyz]
  · intro c hc d hd
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl | rfl
    all_goals assumption

/-- K₂,₃-freeness follows from the three-common-neighbor condition. -/
theorem free_of_three_common_eq {V : Type*} {G : SimpleGraph V}
    (h : ∀ ⦃a b x y z⦄, a ≠ b → G.Adj a x → G.Adj a y → G.Adj a z →
      G.Adj b x → G.Adj b y → G.Adj b z → x = y ∨ x = z ∨ y = z) : K23.Free G := by
  rintro ⟨f⟩
  have hleft : f (Sum.inl 0) ≠ f (Sum.inl 1) := by
    intro heq
    have := f.injective heq
    simp at this
  have hadj (i : Fin 2) (j : Fin 3) : G.Adj (f (Sum.inl i)) (f (Sum.inr j)) :=
    f.toHom.map_adj (by simp [K23])
  have hh := h hleft (hadj 0 0) (hadj 0 1) (hadj 0 2)
    (hadj 1 0) (hadj 1 1) (hadj 1 2)
  rcases hh with hh | hh | hh <;> have := f.injective hh <;> simp at this

/-- At most two common neighbors, as a finite-set cardinality bound. -/
theorem common_neighbors_card_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : K23.Free G) {a b : V} (hab : a ≠ b) :
    ((Finset.univ : Finset V).filter (fun v => G.Adj a v ∧ G.Adj b v)).card ≤ 2 := by
  classical
  by_contra h
  have h' : 2 < ((Finset.univ : Finset V).filter (fun v => G.Adj a v ∧ G.Adj b v)).card := by omega
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp h'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz
  exact hfree (copy_of_three_common G hab hxy hxz hyz hx.1 hy.1 hz.1 hx.2 hy.2 hz.2)

/-- Ordered length-two paths: each ordered distinct endpoint pair has at most two centers. -/
theorem sum_degree_offDiag_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : K23.Free G) :
    (∑ v : V, (G.degree v * G.degree v - G.degree v)) ≤
      2 * (Fintype.card V * Fintype.card V - Fintype.card V) := by
  classical
  let P : Finset (V × V) := (Finset.univ : Finset V).offDiag
  let R : V → V × V → Prop := fun v ab => G.Adj ab.1 v ∧ G.Adj ab.2 v
  have hcount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset V)) (t := P) R
  have habove (v : V) : P.bipartiteAbove R v = (G.neighborFinset v).offDiag := by
    ext ab
    simp only [Finset.mem_bipartiteAbove, P, Finset.mem_offDiag, Finset.mem_univ,
      true_and, R, G.mem_neighborFinset]
    constructor
    · rintro ⟨hne, h1, h2⟩
      exact ⟨h1.symm, h2.symm, hne⟩
    · rintro ⟨h1, h2, hne⟩
      exact ⟨hne, h1.symm, h2.symm⟩
  have hbelow (ab : V × V) (hab : ab ∈ P) :
      ((Finset.univ : Finset V).bipartiteBelow R ab).card ≤ 2 := by
    have hne : ab.1 ≠ ab.2 := (Finset.mem_offDiag.mp hab).2.2
    exact common_neighbors_card_le_two G hfree hne
  calc
    (∑ v : V, (G.degree v * G.degree v - G.degree v)) =
        ∑ v : V, (P.bipartiteAbove R v).card := by
      apply Finset.sum_congr rfl
      intro v _
      rw [habove]
      simp [Finset.offDiag_card, G.card_neighborFinset_eq_degree]
    _ = ∑ ab ∈ P, ((Finset.univ : Finset V).bipartiteBelow R ab).card := hcount
    _ ≤ ∑ _ab ∈ P, 2 := Finset.sum_le_sum hbelow
    _ = 2 * (Fintype.card V * Fintype.card V - Fintype.card V) := by
      simp [P, Finset.offDiag_card, Nat.mul_comm]

/-- The K₂,₃ version of the quadratic path-counting inequality. -/
theorem free_quadratic {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : K23.Free G) :
    (2 * (G.edgeFinset.card : ℝ)) ^ 2 ≤
      (Fintype.card V : ℝ) * (2 * ((Fintype.card V : ℝ) ^ 2 - Fintype.card V) +
        2 * (G.edgeFinset.card : ℝ)) := by
  classical
  have hcount := sum_degree_offDiag_le G hfree
  have hcountR :
      (∑ v : V, (((G.degree v * G.degree v - G.degree v : ℕ) : ℝ))) ≤
        2 * (((Fintype.card V * Fintype.card V - Fintype.card V : ℕ) : ℝ)) := by
    exact_mod_cast hcount
  simp only [C4Investigation.cast_mul_self_sub] at hcountR
  rw [Finset.sum_sub_distrib] at hcountR
  have hdegrees : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hdegrees] at hcountR
  have hsum_sq : (∑ v : V, (G.degree v : ℝ) ^ 2) ≤
      2 * ((Fintype.card V : ℝ) ^ 2 - Fintype.card V) + 2 * (G.edgeFinset.card : ℝ) := by
    linarith
  have hcauchy : (∑ v : V, (G.degree v : ℝ)) ^ 2 ≤
      (∑ v : V, (G.degree v : ℝ) ^ 2) * (Fintype.card V : ℝ) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun v => (G.degree v : ℝ)) (fun _ => (1 : ℝ))
  rw [hdegrees] at hcauchy
  have hm := mul_le_mul_of_nonneg_right hsum_sq (show (0 : ℝ) ≤ Fintype.card V from Nat.cast_nonneg _)
  nlinarith

/-- The universal sharp-leading-order bound, in explicit form. -/
theorem free_edges_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : K23.Free G) :
    (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 *
      (Real.sqrt (2 * (Fintype.card V : ℝ)) + 1) := by
  classical
  let N : ℝ := Fintype.card V
  let M : ℝ := G.edgeFinset.card
  by_cases hN : N = 0
  · have hv : Fintype.card V = 0 := by
      dsimp [N] at hN
      exact_mod_cast hN
    have hm := card_edgeFinset_le_card_choose_two (G := G)
    rw [hv] at hm
    have hm0 : G.edgeFinset.card = 0 := by simpa using hm
    simp [N, hN, hm0]
  · have hNpos : 0 < N := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hN)
    have hquad : (2 * M) ^ 2 ≤ N * (2 * (N ^ 2 - N) + 2 * M) :=
      free_quadratic G hfree
    have hmul : (2 * M) ^ 2 ≤ (2 * N - 2 + 2 * M / N) * N ^ 2 := by
      have hid : (2 * N - 2 + 2 * M / N) * N ^ 2 = N * (2 * (N ^ 2 - N) + 2 * M) := by
        field_simp
      rw [hid]
      exact hquad
    have hy : (2 * M / N) ^ 2 ≤ 2 * N - 1 + 2 * M / N := by
      have hy' : (2 * M / N) ^ 2 ≤ 2 * N - 2 + 2 * M / N := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hNpos)]
        exact hmul
      linarith
    have hb := C4Investigation.quadratic_root_bound (show 0 ≤ 2 * N by positivity) hy
    have hb' := (div_le_iff₀ hNpos).mp hb
    dsimp [N, M] at hb' ⊢
    nlinarith

/-- The corresponding bound on the extremal number. -/
theorem extremal_upper (n : ℕ) :
    (extremalNumber n K23 : ℝ) ≤ (n : ℝ) / 2 * (Real.sqrt (2 * (n : ℝ)) + 1) := by
  classical
  have hnonneg : 0 ≤ (n : ℝ) / 2 * (Real.sqrt (2 * (n : ℝ)) + 1) := by positivity
  have h := (extremalNumber_le_iff_of_nonneg (V := Fin n) K23 hnonneg).2
    (fun G _ hfree => by
      have hbound := free_edges_le G hfree
      simp only [Fintype.card_fin] at hbound
      convert hbound using 1
      · rfl
      · apply congrArg (fun x : ℕ => (x : ℝ))
        apply congrArg Finset.card
        ext e
        simp only [mem_edgeFinset])
  simpa using h

end K23Investigation

/- The sign-quotient construction over a field. -/

namespace K23Field

variable (F : Type*) [Field F]

abbrev Vec := F × F
abbrev NZ := {u : Vec F // u ≠ 0}

def opposite (u : NZ F) : NZ F := ⟨-u.1, neg_ne_zero.mpr u.2⟩

@[simp] lemma opposite_val (u : NZ F) : (opposite F u).1 = -u.1 := rfl
@[simp] lemma opposite_opposite (u : NZ F) : opposite F (opposite F u) = u := by
  apply Subtype.ext
  simp

def signSetoid : Setoid (NZ F) where
  r u v := u = v ∨ u = opposite F v
  iseqv := ⟨
    (fun u => Or.inl rfl),
    (by
      intro u v h
      rcases h with h | h
      · exact Or.inl h.symm
      · right
        rw [h, opposite_opposite]),
    (by
      intro u v w huv hvw
      rcases huv with huv | huv <;> rcases hvw with hvw | hvw
      · exact Or.inl (huv.trans hvw)
      · exact Or.inr (huv.trans hvw)
      · exact Or.inr (huv.trans (congrArg (opposite F) hvw))
      · left
        rw [huv, hvw, opposite_opposite])⟩

abbrev Point := Quotient (signSetoid F)

def mk (u : NZ F) : Point F := Quotient.mk (signSetoid F) u

@[simp] theorem mk_eq_iff (u v : NZ F) : mk F u = mk F v ↔ u = v ∨ u = opposite F v :=
  Quotient.eq

@[simp] theorem mk_opposite (u : NZ F) : mk F (opposite F u) = mk F u := by
  apply Quotient.sound
  exact Or.inr rfl

noncomputable instance [Fintype F] : Fintype (Point F) := Fintype.ofFinite _

/-- Dot product, written in coordinates to keep the finite-field algebra explicit. -/
def dot (u v : Vec F) : F := u.1 * v.1 + u.2 * v.2

@[simp] lemma dot_comm (u v : Vec F) : dot F u v = dot F v u := by
  simp only [dot]
  ring

@[simp] lemma dot_neg_left (u v : Vec F) : dot F (-u) v = -dot F u v := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg, neg_mul]
  ring

@[simp] lemma dot_neg_right (u v : Vec F) : dot F u (-v) = -dot F u v := by
  rw [dot_comm, dot_neg_left, dot_comm]

def Signed (x : F) : Prop := x = 1 ∨ x = -1

@[simp] lemma signed_neg (x : F) : Signed F (-x) ↔ Signed F x := by
  simp only [Signed, neg_eq_iff_eq_neg, neg_neg, or_comm]

/-- Incidence is independent of the two chosen signs. -/
def incidence (a b : Point F) : Prop :=
  Quotient.liftOn₂ a b (fun u v => Signed F (dot F u.1 v.1)) (by
    intro a b c d hac hbd
    change a = c ∨ a = opposite F c at hac
    change b = d ∨ b = opposite F d at hbd
    rcases hac with rfl | rfl <;> rcases hbd with rfl | rfl
    · rfl
    · simp
    · simp
    · simp)

@[simp] lemma incidence_mk (u v : NZ F) :
    incidence F (mk F u) (mk F v) ↔ Signed F (dot F u.1 v.1) := Iff.rfl

lemma incidence_comm (a b : Point F) : incidence F a b ↔ incidence F b a := by
  induction a using Quotient.inductionOn with | _ a =>
  induction b using Quotient.inductionOn with | _ b =>
  change Signed F (dot F a.1 b.1) ↔ Signed F (dot F b.1 a.1)
  rw [dot_comm F]

/-- The ±1 dot-product graph, with all loops deleted. -/
def graph : SimpleGraph (Point F) where
  Adj a b := a ≠ b ∧ incidence F a b
  symm := ⟨by
    intro a b h
    exact ⟨h.1.symm, (incidence_comm F _ _).mp h.2⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

@[simp] lemma graph_adj_mk (u v : NZ F) :
    (graph F).Adj (mk F u) (mk F v) ↔
      mk F u ≠ mk F v ∧ Signed F (dot F u.1 v.1) := Iff.rfl

/-- In odd characteristic no nonzero vector equals its negative. -/
lemma opposite_ne_self (h2 : (2 : F) ≠ 0) (u : NZ F) : opposite F u ≠ u := by
  intro h
  have hv : -u.1 = u.1 := congrArg Subtype.val h
  have hx : -u.1.1 = u.1.1 := congrArg Prod.fst hv
  have hy : -u.1.2 = u.1.2 := congrArg Prod.snd hv
  have hx' : (2 : F) * u.1.1 = 0 := by linear_combination -hx
  have hy' : (2 : F) * u.1.2 = 0 := by linear_combination -hy
  have hx0 : u.1.1 = 0 := (mul_eq_zero.mp hx').resolve_left h2
  have hy0 : u.1.2 = 0 := (mul_eq_zero.mp hy').resolve_left h2
  apply u.2
  exact Prod.ext hx0 hy0

/-- A class has exactly two different representatives. -/
noncomputable def repPair (h2 : (2 : F) ≠ 0) : Point F × Bool ≃ NZ F := by
  classical
  let f : Point F × Bool → NZ F := fun t =>
    if t.2 then Quotient.out t.1 else opposite F (Quotient.out t.1)
  have hfclass (q : Point F) (b : Bool) : mk F (f (q, b)) = q := by
    cases b
    · change mk F (opposite F (Quotient.out q)) = q
      rw [mk_opposite]
      exact Quotient.out_eq q
    · exact Quotient.out_eq q
  have hinj : Function.Injective f := by
    rintro ⟨q, b⟩ ⟨r, c⟩ h
    have hqr : q = r := by
      calc
        q = mk F (f (q, b)) := (hfclass q b).symm
        _ = mk F (f (r, c)) := congrArg (mk F) h
        _ = r := hfclass r c
    subst r
    cases b <;> cases c <;> simp only [f, Bool.false_eq_true, ite_false,
      ite_true, Prod.mk.injEq, true_and] at h ⊢
    all_goals first
      | exact (opposite_ne_self F h2 (Quotient.out q) h).elim
      | exact (opposite_ne_self F h2 (Quotient.out q) h.symm).elim
  have hsurj : Function.Surjective f := by
    intro u
    let q := mk F u
    have he : mk F u = mk F (Quotient.out q) := by
      simp [q, mk, Quotient.out_eq]
    rcases (mk_eq_iff F _ _).mp he with he | he
    · refine ⟨(q, true), ?_⟩
      simpa [f] using he.symm
    · refine ⟨(q, false), ?_⟩
      simpa [f] using he.symm
  exact Equiv.ofBijective f ⟨hinj, hsurj⟩

/-- The nonzero vectors have `q² - 1` elements. -/
lemma nz_card [Fintype F] : Fintype.card (NZ F) = Fintype.card F ^ 2 - 1 := by
  classical
  simp [NZ, Vec, Fintype.card_prod, pow_two]

/-- Twice the number of sign classes equals `q² - 1`. -/
theorem point_card_twice [Fintype F] (h2 : (2 : F) ≠ 0) :
    2 * Fintype.card (Point F) = Fintype.card F ^ 2 - 1 := by
  classical
  have h := Fintype.card_congr (repPair F h2)
  simpa [nz_card F, Fintype.card_prod, Nat.mul_comm] using h


/-- Every ±1 incidence has a representative with dot product exactly 1. -/
lemma normalized_representative (u : NZ F) (x : Point F)
    (h : incidence F (mk F u) x) :
    ∃ w : NZ F, mk F w = x ∧ dot F u.1 w.1 = 1 := by
  induction x using Quotient.inductionOn with | _ v =>
  change Signed F (dot F u.1 v.1) at h
  rcases h with h | h
  · exact ⟨v, rfl, h⟩
  · refine ⟨opposite F v, mk_opposite F v, ?_⟩
    simp [h]

/-- Determinant of the two coordinate rows. -/
def determinant (u v : Vec F) : F := u.1 * v.2 - u.2 * v.1

/-- If different sign classes share an incidence, the two vectors are linearly independent. -/
lemma determinant_ne_zero_of_incidence (u v w : NZ F)
    (huv : mk F u ≠ mk F v) (huw : dot F u.1 w.1 = 1)
    (hvw : Signed F (dot F v.1 w.1)) : determinant F u.1 v.1 ≠ 0 := by
  intro hdet
  dsimp [determinant] at hdet
  dsimp [dot] at huw hvw
  rcases hvw with hvw | hvw
  · have hx : v.1.1 = u.1.1 := by
      linear_combination u.1.1 * hvw - v.1.1 * huw - w.1.2 * hdet
    have hy : v.1.2 = u.1.2 := by
      linear_combination u.1.2 * hvw - v.1.2 * huw + w.1.1 * hdet
    have he : v = u := Subtype.ext (Prod.ext hx hy)
    exact huv (congrArg (mk F) he.symm)
  · have hx : v.1.1 = -u.1.1 := by
      linear_combination u.1.1 * hvw - v.1.1 * huw - w.1.2 * hdet
    have hy : v.1.2 = -u.1.2 := by
      linear_combination u.1.2 * hvw - v.1.2 * huw + w.1.1 * hdet
    have he : v = opposite F u := Subtype.ext (Prod.ext hx hy)
    apply huv
    rw [he, mk_opposite]

/-- Two nonsingular linear equations have at most one simultaneous solution. -/
lemma solution_unique (u v x y : Vec F) (hdet : determinant F u v ≠ 0)
    (hux : dot F u x = 1) (huy : dot F u y = 1)
    (hv : dot F v x = dot F v y) : x = y := by
  have hx : determinant F u v * (x.1 - y.1) = 0 := by
    dsimp [determinant, dot] at *
    linear_combination v.2 * hux - v.2 * huy - u.2 * hv
  have hy : determinant F u v * (x.2 - y.2) = 0 := by
    dsimp [determinant, dot] at *
    linear_combination -v.1 * hux + v.1 * huy + u.1 * hv
  apply Prod.ext
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdet)

/-- No two distinct sign classes have three distinct common neighbors. -/
theorem three_common_eq {a b x y z : Point F} (hab : a ≠ b)
    (hax : (graph F).Adj a x) (hay : (graph F).Adj a y) (haz : (graph F).Adj a z)
    (hbx : (graph F).Adj b x) (hby : (graph F).Adj b y) (hbz : (graph F).Adj b z) :
    x = y ∨ x = z ∨ y = z := by
  induction a using Quotient.inductionOn with | _ u =>
  induction b using Quotient.inductionOn with | _ v =>
  change mk F u ≠ mk F v at hab
  have hax' : incidence F (mk F u) x := hax.2
  have hay' : incidence F (mk F u) y := hay.2
  have haz' : incidence F (mk F u) z := haz.2
  obtain ⟨xx, hxx, hux⟩ := normalized_representative F u x hax'
  obtain ⟨yy, hyy, huy⟩ := normalized_representative F u y hay'
  obtain ⟨zz, hzz, huz⟩ := normalized_representative F u z haz'
  have hvx : Signed F (dot F v.1 xx.1) := by
    change incidence F (mk F v) (mk F xx)
    rw [hxx]
    exact hbx.2
  have hvy : Signed F (dot F v.1 yy.1) := by
    change incidence F (mk F v) (mk F yy)
    rw [hyy]
    exact hby.2
  have hvz : Signed F (dot F v.1 zz.1) := by
    change incidence F (mk F v) (mk F zz)
    rw [hzz]
    exact hbz.2
  have hdet : determinant F u.1 v.1 ≠ 0 :=
    determinant_ne_zero_of_incidence F u v xx hab hux hvx
  have hpigeon : dot F v.1 xx.1 = dot F v.1 yy.1 ∨
      dot F v.1 xx.1 = dot F v.1 zz.1 ∨ dot F v.1 yy.1 = dot F v.1 zz.1 := by
    rcases hvx with hx | hx <;> rcases hvy with hy | hy <;> rcases hvz with hz | hz <;>
      simp_all
  rcases hpigeon with h | h | h
  · left
    have he := solution_unique F u.1 v.1 xx.1 yy.1 hdet hux huy h
    have he' : xx = yy := Subtype.ext he
    rw [← hxx, ← hyy, he']
  · right; left
    have he := solution_unique F u.1 v.1 xx.1 zz.1 hdet hux huz h
    have he' : xx = zz := Subtype.ext he
    rw [← hxx, ← hzz, he']
  · right; right
    have he := solution_unique F u.1 v.1 yy.1 zz.1 hdet huy huz h
    have he' : yy = zz := Subtype.ext he
    rw [← hyy, ← hzz, he']


/-- The affine line of vectors whose dot product with `u` is 1. -/
abbrev Line (u : NZ F) := {w : Vec F // dot F u.1 w = 1}

noncomputable instance [Fintype F] (u : NZ F) : Fintype (Line F u) := Fintype.ofFinite _

/-- Every such affine line has exactly `|F|` vectors. -/
theorem line_card [Fintype F] (u : NZ F) : Fintype.card (Line F u) = Fintype.card F := by
  classical
  by_cases hfirst : u.1.1 ≠ 0
  · let f : F → Line F u := fun t => ⟨((1 - u.1.2 * t) / u.1.1, t), by
      dsimp [dot]
      field_simp
      ring⟩
    have hinj : Function.Injective f := by
      intro s t he
      exact congrArg (fun w : Line F u => w.1.2) he
    have hsurj : Function.Surjective f := by
      rintro ⟨⟨x, y⟩, hxy⟩
      refine ⟨y, Subtype.ext (Prod.ext ?_ rfl)⟩
      change (1 - u.1.2 * y) / u.1.1 = x
      apply (div_eq_iff hfirst).2
      dsimp [dot] at hxy
      linear_combination -hxy
    exact (Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm
  · have hfirst0 : u.1.1 = 0 := not_ne_iff.mp hfirst
    have hsecond : u.1.2 ≠ 0 := by
      intro he
      apply u.2
      exact Prod.ext hfirst0 he
    let f : F → Line F u := fun t => ⟨(t, (1 - u.1.1 * t) / u.1.2), by
      dsimp [dot]
      field_simp
      ring⟩
    have hinj : Function.Injective f := by
      intro s t he
      exact congrArg (fun w : Line F u => w.1.1) he
    have hsurj : Function.Surjective f := by
      rintro ⟨⟨x, y⟩, hxy⟩
      refine ⟨x, Subtype.ext (Prod.ext rfl ?_)⟩
      change (1 - u.1.1 * x) / u.1.2 = y
      apply (div_eq_iff hsecond).2
      dsimp [dot] at hxy
      linear_combination -hxy
    exact (Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm

lemma one_ne_neg_one (h2 : (2 : F) ≠ 0) : (1 : F) ≠ -1 := by
  intro h
  apply h2
  linear_combination h

/-- A solution of the normalized equation is necessarily nonzero. -/
def lineToNZ (u : NZ F) (w : Line F u) : NZ F := ⟨w.1, by
  intro hw
  have h := w.2
  rw [hw] at h
  simp [dot] at h⟩

/-- Each incidence class has exactly one representative on the normalized line. -/
noncomputable def lineIncidenceEquiv (h2 : (2 : F) ≠ 0) (u : NZ F) :
    Line F u ≃ {x : Point F // incidence F (mk F u) x} := by
  classical
  let f : Line F u → {x : Point F // incidence F (mk F u) x} := fun w =>
    ⟨mk F (lineToNZ F u w), by
      change Signed F (dot F u.1 w.1)
      exact Or.inl w.2⟩
  have hinj : Function.Injective f := by
    intro x y he
    have heq : mk F (lineToNZ F u x) = mk F (lineToNZ F u y) := congrArg Subtype.val he
    rcases (mk_eq_iff F _ _).mp heq with h | h
    · have hval : (lineToNZ F u x).1 = (lineToNZ F u y).1 :=
        congrArg (fun w : NZ F => w.1) h
      exact Subtype.ext hval
    · have hxy : x.1 = -y.1 := congrArg Subtype.val h
      have hone : (1 : F) = -1 := by
        calc
          1 = dot F u.1 x.1 := x.2.symm
          _ = dot F u.1 (-y.1) := congrArg (dot F u.1) hxy
          _ = -dot F u.1 y.1 := dot_neg_right F u.1 y.1
          _ = -1 := by rw [y.2]
      exact (one_ne_neg_one F h2 hone).elim
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨w, hw, hd⟩ := normalized_representative F u x hx
    refine ⟨⟨w.1, hd⟩, ?_⟩
    apply Subtype.ext
    exact hw
  exact Equiv.ofBijective f ⟨hinj, hsurj⟩

theorem incidence_card [Fintype F] (h2 : (2 : F) ≠ 0) (u : NZ F) :
    Fintype.card {x : Point F // incidence F (mk F u) x} = Fintype.card F := by
  classical
  have h := Fintype.card_congr (lineIncidenceEquiv F h2 u)
  rw [line_card F u] at h
  exact h.symm

/-- Degrees are `|F|` or `|F|-1`, according to whether there was a loop. -/
theorem graph_degree_cases [Fintype F] (h2 : (2 : F) ≠ 0) (a : Point F) :
    (graph F).degree a = Fintype.card F ∨ (graph F).degree a + 1 = Fintype.card F := by
  classical
  induction a using Quotient.inductionOn with | _ u =>
  let N := Finset.univ.filter (fun w : Point F => incidence F (mk F u) w)
  have hN : N.card = Fintype.card F := by
    simpa [N, Fintype.card_subtype] using incidence_card F h2 u
  have hn : (graph F).neighborFinset (mk F u) = N.erase (mk F u) := by
    ext w
    rw [(graph F).mem_neighborFinset (mk F u) w, Finset.mem_erase]
    change (mk F u ≠ w ∧ incidence F (mk F u) w) ↔ (w ≠ mk F u ∧ w ∈ N)
    simp [N, eq_comm]
  change (graph F).degree (mk F u) = Fintype.card F ∨
    (graph F).degree (mk F u) + 1 = Fintype.card F
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hn]
  by_cases hv : mk F u ∈ N
  · right
    simpa [hN] using Finset.card_erase_add_one hv
  · left
    rw [Finset.erase_eq_of_notMem hv, hN]

/-- The degree lower bound, valid also for the smallest fields. -/
theorem graph_min_degree [Fintype F] (h2 : (2 : F) ≠ 0) (a : Point F) :
    Fintype.card F - 1 ≤ (graph F).degree a := by
  rcases graph_degree_cases F h2 a with h | h <;> omega

/-- Summing the degrees counts each edge twice. -/
theorem graph_edges_lower [Fintype F] (h2 : (2 : F) ≠ 0) :
    (Fintype.card F - 1) * Fintype.card (Point F) ≤ 2 * (graph F).edgeFinset.card := by
  classical
  have hsum : (∑ a : Point F, (Fintype.card F - 1)) ≤ ∑ a : Point F, (graph F).degree a :=
    Finset.sum_le_sum fun a _ => graph_min_degree F h2 a
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  simpa [Nat.mul_comm] using hsum

/-- A quotient-free numerical version of the lower bound. -/
theorem graph_edges_lower_twice [Fintype F] (h2 : (2 : F) ≠ 0) :
    (Fintype.card F - 1) * (Fintype.card F ^ 2 - 1) ≤ 4 * (graph F).edgeFinset.card := by
  calc
    _ = 2 * ((Fintype.card F - 1) * Fintype.card (Point F)) := by
      rw [← point_card_twice F h2]
      ring
    _ ≤ 2 * (2 * (graph F).edgeFinset.card) := Nat.mul_le_mul_left 2 (graph_edges_lower F h2)
    _ = _ := by ring

/-- Exact number of vertices, expressed with natural division. -/
theorem point_card [Fintype F] (h2 : (2 : F) ≠ 0) :
    Fintype.card (Point F) = (Fintype.card F ^ 2 - 1) / 2 := by
  have h := point_card_twice F h2
  omega


/-- The other side of the degree count: the number of edges is at most `qN/2`. -/
theorem graph_edges_upper [Fintype F] (h2 : (2 : F) ≠ 0) :
    2 * (graph F).edgeFinset.card ≤ Fintype.card F * Fintype.card (Point F) := by
  classical
  have hsum : (∑ a : Point F, (graph F).degree a) ≤ ∑ _a : Point F, Fintype.card F := by
    apply Finset.sum_le_sum
    intro a _
    rcases graph_degree_cases F h2 a with h | h <;> omega
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  simpa [Nat.mul_comm] using hsum

/-- Both sides of the edge count: the construction has `q³/4 + O(q²)` edges. -/
theorem graph_edge_sandwich [Fintype F] (h2 : (2 : F) ≠ 0) :
    (Fintype.card F - 1) * (Fintype.card F ^ 2 - 1) ≤ 4 * (graph F).edgeFinset.card ∧
      4 * (graph F).edgeFinset.card ≤ Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  refine ⟨graph_edges_lower_twice F h2, ?_⟩
  calc
    4 * (graph F).edgeFinset.card = 2 * (2 * (graph F).edgeFinset.card) := by ring
    _ ≤ 2 * (Fintype.card F * Fintype.card (Point F)) :=
      Nat.mul_le_mul_left 2 (graph_edges_upper F h2)
    _ = Fintype.card F * (Fintype.card F ^ 2 - 1) := by
      rw [← point_card_twice F h2]
      ring


/-- Along any family of finite fields of odd characteristic whose orders tend
    to infinity, the quotient graph has asymptotically `q³/4` edges. -/
theorem graph_edges_equivalent {ι : Type*} (K : ι → Type*)
    [∀ i, Field (K i)] [∀ i, Fintype (K i)] {l : Filter ι}
    (hsize : Tendsto (fun i => Fintype.card (K i)) l atTop)
    (hodd : ∀ᶠ i in l, (2 : K i) ≠ 0) :
    Asymptotics.IsEquivalent l
      (fun i => ((graph (K i)).edgeFinset.card : ℝ))
      (fun i => (1 / 4 : ℝ) * (Fintype.card (K i) : ℝ) ^ 3) := by
  classical
  let Q (i : ι) : ℝ := Fintype.card (K i)
  let E (i : ι) : ℝ := (graph (K i)).edgeFinset.card
  let R (i : ι) : ℝ := E i / ((1 / 4 : ℝ) * Q i ^ 3)
  have hQtop : Tendsto Q l atTop := tendsto_natCast_atTop_atTop.comp hsize
  have hQinv : Tendsto (fun i => 1 / Q i) l (𝓝 0) := by
    have h := hQtop.inv_tendsto_atTop
    change Tendsto (fun i : ι => (Q i)⁻¹) l (𝓝 0) at h
    simpa only [one_div] using h
  have hQone : Tendsto (fun i => 1 - 1 / Q i) l (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1)).sub hQinv
    simpa using h
  have hlo : Tendsto (fun i => (1 - 1 / Q i) ^ 3) l (𝓝 1) := by
    simpa using hQone.pow 3
  have hterm : ∀ᶠ i in l, (1 / 4 : ℝ) * Q i ^ 3 ≠ 0 := by
    filter_upwards [hsize.eventually_ge_atTop 1] with i hi
    have hqpos : 0 < Q i := by dsimp [Q]; exact_mod_cast hi
    positivity
  have hleft : ∀ᶠ i in l, (1 - 1 / Q i) ^ 3 ≤ R i := by
    filter_upwards [hodd, hsize.eventually_ge_atTop 1] with i hi hq1
    have hqpos : 0 < Q i := by dsimp [Q]; exact_mod_cast hq1
    have hq0 : Q i ≠ 0 := ne_of_gt hqpos
    have hq2 : 1 ≤ Fintype.card (K i) ^ 2 := by nlinarith
    have hsand := graph_edge_sandwich (K i) hi
    have hl : (Q i - 1) * (Q i ^ 2 - 1) ≤ 4 * E i := by
      have hc : ((((Fintype.card (K i) - 1) *
          (Fintype.card (K i) ^ 2 - 1) : ℕ) : ℝ)) ≤ 4 * E i := by
        dsimp [E]
        exact_mod_cast hsand.1
      push_cast [Nat.cast_sub hq1, Nat.cast_sub hq2] at hc
      exact hc
    have hcubic : (Q i - 1) ^ 3 ≤ 4 * E i := by
      nlinarith [sq_nonneg (Q i - 1)]
    have hden : 0 < (1 / 4 : ℝ) * Q i ^ 3 := by positivity
    have heq : 1 - 1 / Q i = (Q i - 1) / Q i := by field_simp
    dsimp [R]
    rw [heq, div_pow, div_le_div_iff₀ (pow_pos hqpos 3) hden]
    have hh := mul_le_mul_of_nonneg_right hcubic (le_of_lt (pow_pos hqpos 3))
    nlinarith
  have hright : ∀ᶠ i in l, R i ≤ 1 := by
    filter_upwards [hodd, hsize.eventually_ge_atTop 1] with i hi hq1
    have hqpos : 0 < Q i := by dsimp [Q]; exact_mod_cast hq1
    have hq2 : 1 ≤ Fintype.card (K i) ^ 2 := by nlinarith
    have hsand := graph_edge_sandwich (K i) hi
    have hu : 4 * E i ≤ Q i * (Q i ^ 2 - 1) := by
      have hc : 4 * E i ≤ (((Fintype.card (K i) *
          (Fintype.card (K i) ^ 2 - 1) : ℕ) : ℝ)) := by
        dsimp [E]
        exact_mod_cast hsand.2
      push_cast [Nat.cast_sub hq2] at hc
      exact hc
    have hden : 0 < (1 / 4 : ℝ) * Q i ^ 3 := by positivity
    dsimp [R]
    rw [div_le_iff₀ hden]
    nlinarith
  have hlim := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds hleft hright
  have hterm' : ∀ᶠ i in l, (1 / 4 : ℝ) * (Fintype.card (K i) : ℝ) ^ 3 ≠ 0 := hterm
  apply (Asymptotics.isEquivalent_iff_tendsto_one hterm').2
  exact hlim

end K23Field

namespace K23Investigation

/-- The sign-quotient graph contains no copy of K₂,₃. -/
theorem quotient_graph_free (F : Type*) [Field F] : K23.Free (K23Field.graph F) := by
  apply free_of_three_common_eq
  intro a b x y z hab hax hay haz hbx hby hbz
  exact K23Field.three_common_eq F hab hax hay haz hbx hby hbz

/-- The quotient construction supplies the sharp lower bound on its orders. -/
theorem extremal_lower_of_field (F : Type*) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) :
    (Fintype.card F - 1) * (Fintype.card F ^ 2 - 1) ≤
      4 * extremalNumber ((Fintype.card F ^ 2 - 1) / 2) K23 := by
  classical
  have hb := card_edgeFinset_le_extremalNumber (quotient_graph_free F)
  rw [K23Field.point_card F h2] at hb
  exact (K23Field.graph_edges_lower_twice F h2).trans (Nat.mul_le_mul_left 4 hb)

/-- In particular, this works over `ZMod p` for every odd prime. -/
theorem extremal_lower_of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (p - 1) * (p ^ 2 - 1) ≤ 4 * extremalNumber ((p ^ 2 - 1) / 2) K23 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  simpa using extremal_lower_of_field (ZMod p) h2

/-- Padding a K₂,₃-free graph by isolated vertices preserves freeness. -/
theorem free_map {V W : Type*} (G : SimpleGraph V) (hfree : K23.Free G)
    (f : V ↪ W) : K23.Free (G.map f) := by
  apply free_of_three_common_eq
  intro a b x y z hab hax hay haz hbx hby hbz
  obtain ⟨a', x', hax', rfl, rfl⟩ := (SimpleGraph.map_adj f G a x).mp hax
  obtain ⟨b', y', hby', rfl, rfl⟩ := (SimpleGraph.map_adj f G b y).mp hby
  obtain ⟨a'', z', haz', ha, rfl⟩ := (SimpleGraph.map_adj f G (f a') z).mp haz
  have haa : a'' = a' := f.injective ha
  subst a''
  have hab' : a' ≠ b' := fun h => hab (congrArg f h)
  have hay' : G.Adj a' y' := SimpleGraph.map_adj_apply.mp hay
  have hbx' : G.Adj b' x' := SimpleGraph.map_adj_apply.mp hbx
  have hbz' : G.Adj b' z' := SimpleGraph.map_adj_apply.mp hbz
  by_contra h
  push Not at h
  have hxy : x' ≠ y' := fun he => h.1 (congrArg f he)
  have hxz : x' ≠ z' := fun he => h.2.1 (congrArg f he)
  have hyz : y' ≠ z' := fun he => h.2.2 (congrArg f he)
  exact hfree (copy_of_three_common G hab' hxy hxz hyz hax' hay' haz' hbx' hby' hbz')

lemma k23_ne_bot : K23 ≠ ⊥ := by
  intro h
  have hadj : K23.Adj (Sum.inl 0) (Sum.inr 0) := by simp [K23]
  rw [h] at hadj
  exact hadj

/-- K₂,₃ extremal numbers are monotone under isolated-vertex padding. -/
theorem extremal_mono {m n : ℕ} (h : m ≤ n) :
    extremalNumber m K23 ≤ extremalNumber n K23 := by
  classical
  obtain ⟨G, _, hG⟩ := exists_isExtremal_free (V := Fin m) k23_ne_bot
  have hG' := isExtremal_free_iff.mp hG
  simp only [Fintype.card_fin] at hG'
  let f : Fin m ↪ Fin n := Fin.castLEEmb h
  have hlower := card_edgeFinset_le_extremalNumber (free_map G hG'.1 f)
  have hcard : (G.map f).edgeFinset.card = G.edgeFinset.card := by
    have hm := card_edgeFinset_map f G
    convert hm using 1; congr 1; ext e; simp only [mem_edgeFinset]
  rw [hcard] at hlower
  simp only [Fintype.card_fin] at hlower
  rw [← hG'.2]
  convert hlower using 1

end K23Investigation

namespace K23Investigation

/-- The target normalization, written using √(2n), matches the conventional constant. -/
lemma target_eq (n : ℕ) :
    (1 / Real.sqrt 2) * (n : ℝ) ^ (3 / 2 : ℝ) =
      ((1 / 2 : ℝ) * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hc : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp
    nlinarith
  rw [hc, C4Investigation.nat_rpow_three_halves, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The `2n` rescaling tends to infinity. -/
lemma twice_tendsto : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
  apply tendsto_atTop_atTop.2
  intro b
  exact ⟨b, by intro n hn; omega⟩

lemma sqrt_twice_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt (2 * (n : ℝ))) atTop atTop := by
  have hs := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp twice_tendsto
  change Tendsto (fun n : ℕ => Real.sqrt (((2 * n : ℕ) : ℝ))) atTop atTop at hs
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hs

lemma inv_sqrt_twice_tendsto :
    Tendsto (fun n : ℕ => 1 / Real.sqrt (2 * (n : ℝ))) atTop (𝓝 0) := by
  have h := sqrt_twice_tendsto.inv_tendsto_atTop
  change Tendsto (fun n : ℕ => (Real.sqrt (2 * (n : ℝ)))⁻¹) atTop (𝓝 0) at h
  simpa only [one_div] using h

/-- Squeezing by the prime construction proves the exact asymptotic as soon as
    a suitably close sequence of prime orders is given. -/
theorem equivalent_of_approximating_primes (p : ℕ → ℕ)
    (hprime : ∀ᶠ n in atTop, (p n).Prime)
    (hp3 : ∀ᶠ n in atTop, 3 ≤ p n)
    (hsize : ∀ᶠ n in atTop, ((p n) ^ 2 - 1) / 2 ≤ n)
    (happrox : Tendsto (fun n : ℕ => (p n : ℝ) / Real.sqrt (2 * (n : ℝ))) atTop (𝓝 1)) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n K23 : ℝ))
      (fun n : ℕ => (1 / Real.sqrt 2) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  let R (n : ℕ) : ℝ := (extremalNumber n K23 : ℝ) /
    (((1 / 2 : ℝ) * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)))
  have hterm : ∀ᶠ n : ℕ in atTop,
      (1 / Real.sqrt 2) * (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [target_eq]
    positivity
  apply (Asymptotics.isEquivalent_iff_tendsto_one hterm).2
  have hclose : Tendsto (fun n : ℕ => ((p n : ℝ) - 1) / Real.sqrt (2 * (n : ℝ)))
      atTop (𝓝 1) := by
    have hh := happrox.sub inv_sqrt_twice_tendsto
    have heq : (fun n : ℕ => (p n : ℝ) / Real.sqrt (2 * (n : ℝ)) -
        1 / Real.sqrt (2 * (n : ℝ))) =
        (fun n : ℕ => ((p n : ℝ) - 1) / Real.sqrt (2 * (n : ℝ))) := by
      funext n
      ring
    rw [heq] at hh
    simpa using hh
  have hlo : Tendsto (fun n : ℕ => (((p n : ℝ) - 1) /
      Real.sqrt (2 * (n : ℝ))) ^ 3) atTop (𝓝 1) := by
    simpa using hclose.pow 3
  have hup : Tendsto (fun n : ℕ => 1 + 1 / Real.sqrt (2 * (n : ℝ))) atTop (𝓝 1) := by
    simpa using inv_sqrt_twice_tendsto.const_add 1
  have hleft : ∀ᶠ n : ℕ in atTop, (((p n : ℝ) - 1) /
      Real.sqrt (2 * (n : ℝ))) ^ 3 ≤ R n := by
    filter_upwards [hprime, hp3, hsize, eventually_ge_atTop (1 : ℕ)] with n hp hp3n hpn hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hspos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
    have hmono := extremal_mono hpn
    have hnat := (extremal_lower_of_prime hp hp3n).trans (Nat.mul_le_mul_left 4 hmono)
    have hp1 : 1 ≤ p n := by omega
    have hp2 : 1 ≤ (p n) ^ 2 := by nlinarith
    have hr : ((p n : ℝ) - 1) * ((p n : ℝ) ^ 2 - 1) ≤
        4 * (extremalNumber n K23 : ℝ) := by
      have hr' : ((((p n - 1) * ((p n) ^ 2 - 1) : ℕ) : ℝ)) ≤
          4 * (extremalNumber n K23 : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub hp1, Nat.cast_sub hp2] at hr'
      exact hr'
    have hlower : ((p n : ℝ) - 1) ^ 3 ≤ 4 * (extremalNumber n K23 : ℝ) := by
      nlinarith [sq_nonneg ((p n : ℝ) - 1)]
    have hden : 0 < ((1 / 2 : ℝ) * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) := by positivity
    have hid : ((1 / 2 : ℝ) * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) =
        Real.sqrt (2 * (n : ℝ)) ^ 3 / 4 := by
      have hh := congrArg (fun x : ℝ => x * Real.sqrt (2 * (n : ℝ))) hsq
      nlinarith
    dsimp [R]
    rw [div_pow, div_le_div_iff₀ (pow_pos hspos 3) hden, hid]
    have hm := mul_le_mul_of_nonneg_right hlower (le_of_lt (pow_pos hspos 3))
    nlinarith
  have hright : ∀ᶠ n : ℕ in atTop, R n ≤ 1 + 1 / Real.sqrt (2 * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hspos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
    have hden : 0 < ((1 / 2 : ℝ) * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) := by positivity
    have hb := extremal_upper n
    dsimp [R]
    rw [div_le_iff₀ hden]
    have heq : (1 + 1 / Real.sqrt (2 * (n : ℝ))) *
        (((1 / 2 : ℝ) * (n : ℝ)) * Real.sqrt (2 * (n : ℝ))) =
          (n : ℝ) / 2 * (Real.sqrt (2 * (n : ℝ)) + 1) := by
      field_simp
    rw [heq]
    exact hb
  have hlim := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup hleft hright
  change Tendsto (fun n : ℕ => (extremalNumber n K23 : ℝ) /
    ((1 / Real.sqrt 2) * (n : ℝ) ^ (3 / 2 : ℝ))) atTop (𝓝 1)
  simpa only [R, target_eq] using hlim

end K23Investigation

namespace K23Investigation

/-- The largest prime at most `k` (zero if none exists). -/
def lastPrime (k : ℕ) : ℕ := Nat.findGreatest Nat.Prime k

lemma lastPrime_le (k : ℕ) : lastPrime k ≤ k := Nat.findGreatest_le k

lemma lastPrime_prime_eventually : ∀ᶠ k : ℕ in atTop, (lastPrime k).Prime := by
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with k hk
  exact Nat.findGreatest_spec hk Nat.prime_three

lemma lastPrime_ge_three_eventually : ∀ᶠ k : ℕ in atTop, 3 ≤ lastPrime k := by
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with k hk
  exact Nat.le_findGreatest hk Nat.prime_three

/-- Unconditional relative prime gaps imply the largest prime ≤ k is asymptotic to k. -/
theorem lastPrime_ratio_tendsto :
    Tendsto (fun k : ℕ => (lastPrime k : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
  have hgap := C4Complete.relative_prime_gaps
  apply tendsto_order.2
  constructor
  · intro a ha
    let ε : ℝ := (1 - a) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [hgap ε hε, eventually_ge_atTop (1 : ℕ)] with k hkg hk
    obtain ⟨r, hr, hrle, hrdiff⟩ := hkg
    have hrq : r ≤ lastPrime k := Nat.le_findGreatest hrle hr
    have hrqR : (r : ℝ) ≤ lastPrime k := by exact_mod_cast hrq
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hgap' : (k : ℝ) - (lastPrime k : ℝ) ≤ ε * (k : ℝ) := by linarith
    apply (lt_div_iff₀ hkpos).2
    dsimp [ε] at hgap'
    nlinarith
  · intro a ha
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hle : (lastPrime k : ℝ) ≤ k := by exact_mod_cast lastPrime_le k
    have hr : (lastPrime k : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).2 hle
    linarith

/-- The sharp K₂,₃ asymptotic, with no prime-gap assumption. -/
theorem k23_equivalent :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n K23 : ℝ))
      (fun n : ℕ => (1 / Real.sqrt 2) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  let k (n : ℕ) := (2 * n).sqrt - 2
  let p (n : ℕ) := lastPrime (k n)
  have hsNat : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.sqrt_le_sqrt h)
    intro t
    exact ⟨t ^ 2, by simp⟩
  have hk : Tendsto k atTop atTop := (tendsto_sub_atTop_nat 2).comp (hsNat.comp twice_tendsto)
  have hprime : ∀ᶠ n in atTop, (p n).Prime := hk.eventually lastPrime_prime_eventually
  have hp3 : ∀ᶠ n in atTop, 3 ≤ p n := hk.eventually lastPrime_ge_three_eventually
  have hsize : ∀ᶠ n in atTop, ((p n) ^ 2 - 1) / 2 ≤ n := by
    filter_upwards with n
    have hle : p n ≤ (2 * n).sqrt := by
      dsimp [p, k]
      exact (lastPrime_le _).trans (Nat.sub_le _ _)
    have hp_sq := Nat.mul_self_le_mul_self hle
    have hsq := Nat.sqrt_le (2 * n)
    have hp2 : (p n) ^ 2 ≤ 2 * n := by nlinarith
    have hdiv := Nat.div_le_div_right ((Nat.sub_le ((p n) ^ 2) 1).trans hp2) (c := 2)
    simpa using hdiv
  have happrox : Tendsto (fun n : ℕ => (p n : ℝ) / Real.sqrt (2 * (n : ℝ))) atTop (𝓝 1) := by
    have hq : Tendsto (fun n : ℕ => (lastPrime (k n) : ℝ) / (k n : ℝ)) atTop (𝓝 1) :=
      lastPrime_ratio_tendsto.comp hk
    have ht := C4Investigation.truncated_sqrt_ratio.comp twice_tendsto
    change Tendsto (fun n : ℕ => ((((2 * n).sqrt - 2 : ℕ) : ℝ)) /
      Real.sqrt (((2 * n : ℕ) : ℝ))) atTop (𝓝 1) at ht
    have ht' : Tendsto (fun n : ℕ => ((k n : ℕ) : ℝ) / Real.sqrt (2 * (n : ℝ))) atTop (𝓝 1) := by
      simpa only [k, Nat.cast_mul, Nat.cast_ofNat] using ht
    have hprod := hq.mul ht'
    have heq : (fun n : ℕ => ((lastPrime (k n) : ℝ) / (k n : ℝ)) *
        ((k n : ℝ) / Real.sqrt (2 * (n : ℝ)))) =ᶠ[atTop]
        (fun n : ℕ => (p n : ℝ) / Real.sqrt (2 * (n : ℝ))) := by
      filter_upwards [hk.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)] with n hkpos hn
      have hk0 : (k n : ℝ) ≠ 0 := by exact_mod_cast (show k n ≠ 0 by omega)
      have hs0 : Real.sqrt (2 * (n : ℝ)) ≠ 0 := by
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
        exact ne_of_gt (Real.sqrt_pos.2 (by positivity))
      dsimp [p]
      field_simp
    have hprod' : Tendsto (fun n : ℕ => ((lastPrime (k n) : ℝ) / (k n : ℝ)) *
        ((k n : ℝ) / Real.sqrt (2 * (n : ℝ)))) atTop (𝓝 1) := by simpa using hprod
    exact Tendsto.congr' heq hprod'
  exact equivalent_of_approximating_primes p hprime hp3 hsize happrox

/-- The exact power-law parameters for K₂,₃. -/
theorem k23_power_law :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n K23 : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) := by
  refine ⟨3 / 2, 1 / Real.sqrt 2, by norm_num, ?_, k23_equivalent⟩
  positivity

end K23Investigation

namespace K23Investigation

/-- The same K₂,₃ graph with its five vertices labeled by `Fin 5`. -/
def K23Fin : SimpleGraph (Fin 5) :=
  K23.map (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5)

/-- Relabeling the complete bipartite graph does not change its graph structure. -/
def k23FinIso : K23 ≃g K23Fin :=
  SimpleGraph.Iso.map (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5) K23

lemma k23_bipartite : K23.IsBipartite := by
  apply (chromaticNumber_le_two_iff_isBipartite).mp
  rw [SimpleGraph.CompleteBipartiteGraph.chromaticNumber]

lemma k23_edges : K23.edgeFinset.card = 6 := by
  apply ENat.natCast_inj.mp
  calc
    (K23.edgeFinset.card : ℕ∞) = K23.edgeSet.encard := by
      rw [← SimpleGraph.coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard]
    _ = ENat.card (Fin 2) * ENat.card (Fin 3) :=
      SimpleGraph.encard_edgeSet_completeBipartiteGraph
    _ = 6 := by simp; norm_num

lemma k23_contains_c4 : Nonempty (C4Investigation.C4.Copy K23) := by
  apply C4Investigation.c4_copy_of_common_neighbors K23
    (a := Sum.inl 0) (b := Sum.inl 1) (x := Sum.inr 0) (y := Sum.inr 1)
  all_goals simp [K23]

lemma k23_not_acyclic : ¬ K23.IsAcyclic := by
  intro hac
  obtain ⟨f⟩ := k23_contains_c4
  exact C4Investigation.c4_not_acyclic (hac.comap f.toHom f.injective)

/-- The `Fin 5` forbidden graph meets the problem's bipartite condition. -/
theorem k23Fin_bipartite : K23Fin.IsBipartite := by
  apply (chromaticNumber_le_two_iff_isBipartite).mp
  rw [← chromaticNumber_congr k23FinIso]
  exact (chromaticNumber_le_two_iff_isBipartite).mpr k23_bipartite

/-- It is genuinely cyclic: it contains a copy of the four-cycle. -/
theorem k23Fin_not_acyclic : ¬ K23Fin.IsAcyclic := by
  intro h
  exact k23_not_acyclic (k23FinIso.isAcyclic_iff.mpr h)

/-- It has all six edges of the complete bipartite graph. -/
theorem k23Fin_edges : K23Fin.edgeFinset.card = 6 := by
  rw [← k23FinIso.card_edgeFinset_eq]
  exact k23_edges

/-- Sharp asymptotic with the forbidden graph explicitly labeled by `Fin 5`. -/
theorem k23Fin_equivalent :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n K23Fin : ℝ))
      (fun n : ℕ => (1 / Real.sqrt 2) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hh (n : ℕ) : extremalNumber n K23Fin = extremalNumber n K23 :=
    (extremalNumber_congr_right k23FinIso).symm
  simpa only [hh] using k23_equivalent

/-- The precise power-law conclusion for the five-vertex forbidden graph. -/
theorem k23Fin_power_law :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n K23Fin : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) := by
  refine ⟨3 / 2, 1 / Real.sqrt 2, by norm_num, ?_, k23Fin_equivalent⟩
  positivity

/-- A cyclic bipartite instance satisfying the exact conclusion in the specification. -/
theorem cyclic_bipartite_power_law_instance :
    ∃ (H : SimpleGraph (Fin 5)), H.IsBipartite ∧ ¬ H.IsAcyclic ∧ 2 ≤ H.edgeFinset.card ∧
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n H : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α) := by
  exact ⟨K23Fin, k23Fin_bipartite, k23Fin_not_acyclic,
    by rw [k23Fin_edges]; decide, k23Fin_power_law⟩

end K23Investigation
