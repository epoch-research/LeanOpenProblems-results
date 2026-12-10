import Submission.HeightCover14

/-! Bounded two-round generation in a pinned four-uniform incidence configuration. -/
namespace Erdos101.PinnedSeed14
open Finset
open scoped BigOperators
noncomputable section

variable {V D : Type*} [DecidableEq V] [DecidableEq D]

/-- A bounded-size set of labels hitting the neighborhoods of all but a small fraction
of the rows of a dense relation, by greedily selecting a high-degree remaining label. -/
theorem small_hitting (S : Finset V) (T : Finset D) (N : V → Finset D)
    (n K L : ℕ) (hn : 0<n) (hK : 0<K) (hL : 0<L) (hS : S.card ≤ n) (hT : T.card ≤ n)
    (hs : ∀ x∈S, N x ⊆ T) (hdeg : ∀ x∈S, n ≤ K*(N x).card) :
    ∃ J ⊆ T, J.card ≤ K*L ∧ L*(S.filter fun x => ¬ (N x ∩ J).Nonempty).card ≤ n := by
  classical
  let good := fun J : Finset D => S.filter fun x => (N x ∩ J).Nonempty
  let bad := fun J : Finset D => S.filter fun x => ¬ (N x ∩ J).Nonempty
  have split (J : Finset D) : (good J).card + (bad J).card = S.card := by
    exact card_filter_add_card_filter_not ..
  let Goal := ∃ J ⊆ T, J.card ≤ K*L ∧ L*(bad J).card ≤ n
  have build (k : ℕ) (hk : k ≤ K*L) : Goal ∨ ∃ J⊆T, J.card ≤ k ∧ k*n ≤ K*L*(good J).card := by
    induction k with
    | zero => right; exact ⟨∅,empty_subset _,by simp,by simp⟩
    | succ k ih =>
      obtain h | ⟨J,hJ,hJk,hp⟩ := ih (by omega)
      · exact Or.inl h
      by_cases h : L*(bad J).card ≤ n
      · exact Or.inl ⟨J,hJ,hJk.trans (by omega),h⟩
      have hpos : (bad J).Nonempty := card_pos.mp <| Nat.pos_of_mul_pos_left (hn.trans (lt_of_not_ge h))
      have tpos : T.Nonempty := by
        obtain ⟨x,hx⟩ := hpos
        have hxS := (mem_filter.mp hx).1
        exact (card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le (hdeg _ hxS)))).mono (hs _ hxS)
      let hits := fun z => (bad J).filter fun x => z ∈ N x
      have hm : ∑ x∈bad J,(N x).card = ∑ z∈T, (hits z).card := by
        have he {x} (hx : x∈bad J) : N x = T.filter (·∈N x) := by
          ext z; simp [and_iff_right_of_imp fun hz => hs _ (mem_filter.mp hx).1 hz]
        calc
          _ = ∑ x∈bad J, (T.filter (·∈N x)).card := sum_congr rfl fun _ hx => by rw [←he hx]
          _ = _ := by simp only [hits,card_filter]; exact sum_comm
      obtain ⟨z,hzt,hwin⟩ : ∃ z∈T, (bad J).card ≤ K*(hits z).card := by
        by_contra! hn'
        have ha := sum_le_sum (s:=bad J) (fun x hx => hdeg x (mem_filter.mp hx).1)
        have hb := sum_lt_sum_of_nonempty tpos hn'
        simp only [sum_const,Nat.nsmul_eq_mul,←mul_sum,hm] at ha hb
        exact (ha.trans_lt hb).not_ge <| (Nat.mul_le_mul_right _ hT).trans_eq (Nat.mul_comm ..)
      have hm' : (good J ∪ hits z) ⊆ good (insert z J) := by
        intro x hx
        obtain hx | hx := mem_union.mp hx
        · obtain ⟨hxS,y,hy⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨hxS,y,mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_insert_of_mem (mem_inter.mp hy).2⟩⟩
        · obtain ⟨hb,hz⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨(mem_filter.mp hb).1,z,mem_inter.mpr ⟨hz,mem_insert_self ..⟩⟩
      have hdis : Disjoint (good J) (hits z) := disjoint_left.mpr fun x hx hx' =>
        (mem_filter.mp (mem_filter.mp hx').1).2 (mem_filter.mp hx).2
      have hsuc := card_le_card hm'
      rw [card_union_of_disjoint hdis] at hsuc
      right
      refine ⟨insert z J,insert_subset hzt hJ,(card_insert_le ..).trans (by omega),?_⟩
      have hh : n ≤ K*L*(hits z).card := by
        have hf := (le_of_lt (lt_of_not_ge h)).trans (Nat.mul_le_mul_left L hwin)
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hf
      rw [Nat.succ_mul]
      exact (Nat.add_le_add hp hh).trans ((Nat.mul_add _ _ _).symm.le.trans (Nat.mul_le_mul_left _ hsuc))
  obtain h | ⟨J,hJ,hk,hc⟩ := build (K*L) le_rfl
  · exact h
  · have hfull := Nat.le_of_mul_le_mul_left hc (Nat.mul_pos hK hL)
    have h0 := split J
    have : (bad J).card = 0 := by omega
    exact ⟨J,hJ,hk,by change L*(bad J).card ≤ n; rw [this,mul_zero]; exact Nat.zero_le _⟩

/-- On a dense directed neighbor system, `O(K²)` seeds suffice to give two neighbors
of most vertices in round one, and two *already-determined* neighbors of every vertex
in the second round.  Neighborhoods are arbitrary: no expansion assumption. -/
theorem two_round {X : Finset V} (N : V → Finset V) (K n : ℕ) (hK : 0<K)
    (hX : X.card≤n) (hn : 4*K ≤ n) (hN : ∀ x ∈ X, N x ⊆ X)
    (hd : ∀ x∈X, n ≤ K*(N x).card) :
    ∃ J⊆X, J.card ≤ 24*K^2 ∧ ∃ U⊆X, (∀ x∈U, 1 < (N x ∩ J).card) ∧
      ∀ x∈X, 1 < (N x ∩ U).card := by
  classical
  have hn' : 0<n := by omega
  obtain ⟨J,hJ,hJc,hBad⟩ := small_hitting X X N n K (8*K) hn' hK (by positivity) hX hX hN hd
  let T := X.filter fun x => (N x ∩ J).Nonempty
  let Z := X.filter fun x => ¬(N x ∩ J).Nonempty
  have heq : T.card + Z.card = X.card := card_filter_add_card_filter_not ..
  have hZ : 8*K*Z.card ≤ n := hBad
  let p := fun x => if h : (N x ∩ J).Nonempty then h.choose else x
  have hp {x} (hx : x∈T) : p x∈N x ∩ J := by
    have he := (mem_filter.mp hx).2
    simpa only [p,dif_pos he] using he.choose_spec
  let N' := fun x => (N x).erase (p x)
  have hdeg' (x) (hx : x∈T) : n ≤ (2*K)*(N' x).card := by
    have hpc := (mem_inter.mp (hp hx)).1
    have hxs := (mem_filter.mp hx).1
    have hdeg := hd x hxs
    have htwo : 4 ≤ (N x).card := Nat.le_of_mul_le_mul_left ((by simpa only [Nat.mul_comm] using hn : K*4≤n).trans hdeg) hK
    have he : (N' x).card = (N x).card-1 := card_erase_of_mem hpc
    calc
      _ ≤ _ := hdeg
      _ ≤ K*(2*(N' x).card) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  obtain ⟨J',hJ',hJc',hBad'⟩ := small_hitting T X N' n (2*K) (8*K) hn' (by positivity) (by positivity)
    ((card_le_card (filter_subset ..)).trans hX) hX (fun x hx => (erase_subset ..).trans (hN x (mem_filter.mp hx).1)) hdeg'
  let U := T.filter fun x => (N' x∩J').Nonempty
  let Z' := T.filter fun x => ¬(N' x∩J').Nonempty
  have hsplit : U.card+Z'.card=T.card := card_filter_add_card_filter_not ..
  have hZ' : 8*K*Z'.card ≤ n := hBad'
  have hUX : U⊆X := (filter_subset ..).trans (filter_subset ..)
  refine ⟨J∪J',union_subset hJ hJ', (card_union_le ..).trans ((Nat.add_le_add hJc hJc').trans_eq (by ring)),
    U,hUX,?_,?_⟩
  · intro x hx
    obtain ⟨hT,y,hy⟩ := mem_filter.mp hx
    have hpx := mem_inter.mp (hp hT)
    obtain ⟨hn',hJ'⟩ := mem_inter.mp hy
    exact one_lt_card.mpr ⟨p x,mem_inter.mpr ⟨hpx.1,mem_union_left _ hpx.2⟩,y,
      mem_inter.mpr ⟨(mem_erase.mp hn').2,mem_union_right _ hJ'⟩,(mem_erase.mp hn').1.symm⟩
  · intro x hx
    have hmissing : (X\U).card = Z.card+Z'.card := by rw [card_sdiff_of_subset hUX]; omega
    have hmiss : (4*K)*(X\U).card ≤ n := by
      rw [hmissing,Nat.mul_add]
      rw [Nat.mul_assoc] at hZ hZ' ⊢
      rw [Nat.mul_assoc]
      omega
    have hlow : 4*K ≤ K*(N x).card := hn.trans (hd _ hx)
    have hl : 4 ≤ (N x).card := Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_comm] using hlow) hK
    have hcut := card_inter_add_card_sdiff (N x) U
    have hbound : ((N x)\U).card ≤ (X\U).card := card_le_card fun y hy => by
      obtain ⟨hy,hnu⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨hN _ hx hy,hnu⟩
    have hr : 4*(X\U).card ≤ (N x).card := by
      apply Nat.le_of_mul_le_mul_left (c:=K) _ hK
      calc
        _ = 4*K*(X\U).card := by ring
        _ ≤ n := hmiss
        _ ≤ _ := hd _ hx
    omega

open Erdos101.HeightCover14
/-- A red vertex can be drawn using two incident edges distinguished by known red partners.
Each edge also carries a given static center, hence this is a two-join, one-meet recipe. -/
def Readable (G : Web V) (x : V) (J : Finset V) : Prop :=
  ∃ e ∈ G.star x, ∃ f ∈ G.star x, e ≠ f ∧
    (∃ y∈J, y∈e ∧ y≠x) ∧ ∃ z∈J, z∈f ∧ z≠x

/-- Pinned-web two-round finite seed theorem. `R` is the set of moving vertices, `K,n`
encode its minimum degree; each incident edge contains another moving vertex. -/
theorem pinned_seed (G : Web V) (R : Finset V) (K n : ℕ) (hK : 0<K) (hn : 4*K≤n)
    (hR : R.card≤n) (hd : ∀ x∈R, n≤K*(G.star x).card)
    (hother : ∀ x∈R, ∀ e∈G.star x, ∃ y∈R, y∈e ∧ y≠x) :
    ∃ J⊆R, J.card ≤ 24*K^2 ∧ ∃ U⊆R, (∀ x∈U, Readable G x J) ∧ ∀ x∈R, Readable G x U := by
  classical
  let p := fun (x:V) (e:Finset V) => if h : ∃ y∈R, y∈e ∧ y≠x then h.choose else x
  have hp {x e} (hx : x∈R) (he : e∈G.star x) : p x e ∈R ∧ p x e ∈e ∧ p x e ≠ x := by
    have h := hother x hx e he
    simpa only [p,dif_pos h] using h.choose_spec
  let N := fun x => (G.star x).image (p x)
  have hcard {x} (hx : x∈R) : (N x).card = (G.star x).card := by
    apply card_image_of_injOn
    intro e he f hf eq
    exact G.unique (mem_filter.mp he).1 (mem_filter.mp hf).1 (hp hx he).2.2
      (hp hx he).2.1 (mem_filter.mp he).2 (eq ▸ (hp hx hf).2.1) (mem_filter.mp hf).2
  have hN {x} (hx : x∈R) : N x ⊆ R := by
    intro y hy; obtain ⟨e,he,rfl⟩ := mem_image.mp hy; exact (hp hx he).1
  have readable (S : Finset V) {x} (hx : x∈R) (hcount : 1 < (N x∩S).card) : Readable G x S := by
    obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp hcount
    obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_inter.mp hy).1
    obtain ⟨f,hf,rfl⟩ := mem_image.mp (mem_inter.mp hz).1
    exact ⟨e,he,f,hf,fun eq => hyz (congrArg _ eq),⟨p x e,(mem_inter.mp hy).2,(hp hx he).2⟩,
      p x f,(mem_inter.mp hz).2,(hp hx hf).2⟩
  obtain ⟨J,hJ,hJc,U,hU,h₁,h₂⟩ := two_round N K n hK hR hn (fun _ => hN) (fun x hx => by rw [hcard hx]; exact hd x hx)
  exact ⟨J,hJ,hJc,U,hU,fun x hx => readable J (hU hx) (h₁ x hx),fun x hx => readable U hx (h₂ x hx)⟩
end
end Erdos101.PinnedSeed14
#print axioms Erdos101.PinnedSeed14.pinned_seed

/-! A spectral fork obstruction in moving pinned configurations.  Rank-one differences of
3-row matrices give only three possible two-step gains per pair of endpoints. -/
namespace Erdos101.MatrixFork14
open Finset Matrix Polynomial
open scoped Polynomial BigOperators
noncomputable section

variable {F I : Type*} [Field F]
open Classical

private def pencil (U W : Matrix (Fin 3) (Fin 3) F) : F[X] :=
  Matrix.det ((X : F[X]) • (-W).map Polynomial.C + U.map Polynomial.C)

private lemma pencil_ne_zero {U W : Matrix (Fin 3) (Fin 3) F} (h : U.det ≠ 0) : pencil U W ≠ 0 := by
  intro hh
  have hz := Polynomial.coeff_det_X_add_C_zero (-W) U
  change (pencil U W).coeff 0 = _ at hz
  rw [hh] at hz
  exact h (by simpa using hz.symm)

private lemma pencil_eval (U W : Matrix (Fin 3) (Fin 3) F) (v : F) :
    (pencil U W).eval v = (U - v • W).det := by
  rw [←Polynomial.coe_evalRingHom,pencil,RingHom.map_det]
  congr 1
  ext i j
  change (Polynomial.X * Polynomial.C (-(W i j)) + Polynomial.C (U i j)).eval v = U i j - v * W i j
  simp; ring

private def trim (U : Matrix (Fin 3) I F) (b : Fin 3 → I) := U.submatrix id b

def Catalogue (U W : Matrix (Fin 3) I F) (b : Fin 3 → I) : Finset F :=
  (pencil (trim U b) (trim W b)).roots.toFinset

lemma catalogue_card (U W : Matrix (Fin 3) I F) (b : Fin 3 → I) :
    (Catalogue U W b).card ≤ 3 := by
  let p := pencil (trim U b) (trim W b)
  refine (Multiset.toFinset_card_le p.roots).trans ((Polynomial.card_roots' p).trans ?_)
  exact (Polynomial.natDegree_det_X_add_C_le (-(trim W b)) (trim U b)).trans_eq (by simp)

/-- One two-step arrow with intermediate `V` certifies that its gain is in the same
catalogue as every other two-step arrow between these endpoints.  Only `U` needs a
nonzero compressed minor. Supports and labels of the two differences need not agree. -/
theorem mem_catalogue {U V W : Matrix (Fin 3) I F} {b : Fin 3 → I}
    (hU : (U.submatrix id b).det ≠ 0)
    {g h : F} (hh : h ≠ 0) {u w : Fin 3 → F} {a c : I → F}
    (h₁ : ∀ i j, U i j - g*V i j = u i * a j)
    (h₂ : ∀ i j, W i j - h*V i j = w i * c j) :
    g/h ∈ Catalogue U W b := by
  classical
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots (pencil_ne_zero hU)).2
  change (pencil (trim U b) (trim W b)).eval (g/h) = 0
  rw [pencil_eval]
  have eq : trim U b - (g/h) • (trim W b) =
      Matrix.vecMulVec u (a ∘ b) - (g/h) • Matrix.vecMulVec w (c ∘ b) := by
    ext i j
    simp only [trim,Matrix.submatrix_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.vecMulVec_apply,
      Function.comp_apply,id_eq,smul_eq_mul]
    field_simp [hh]
    linear_combination h*(h₁ i (b j)) - g*(h₂ i (b j))
  rw [eq,Matrix.det_fin_three]
  simp only [Matrix.vecMulVec_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Function.comp_apply]
  ring

/-- A fork catalogue over abstract arrows indexed by a middle label.  A common switching of the
endpoints does not affect finiteness of the original two-step gain set. -/
theorem fork_values {P : Type*} (S : Finset P) (B : P → Matrix (Fin 3) I F)
    (U W : Matrix (Fin 3) I F) (b : Fin 3 → I) (hU : (U.submatrix id b).det ≠ 0)
    (g h : P → F) (r : F) (hh : ∀ p ∈ S, h p ≠ 0)
    (h₁ : ∀ p∈S, ∃ u : Fin 3 → F, ∃ a : I → F, ∀ i j, U i j - g p*B p i j = u i*a j)
    (h₂ : ∀ p∈S, ∃ w : Fin 3 → F, ∃ c : I → F, ∀ i j, W i j - h p*B p i j = w i*c j) :
    (S.image (fun p => r*(g p/h p))).card ≤ 3 := by
  classical
  have hs : S.image (fun p => r*(g p/h p)) ⊆ (Catalogue U W b).image (fun x => r*x) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨u,a,ha⟩ := h₁ p hp
    obtain ⟨w,c,hc⟩ := h₂ p hp
    exact mem_image_of_mem _ (mem_catalogue hU (hh p hp) ha hc)
  exact (card_le_card hs).trans (card_image_le.trans (catalogue_card ..))

end
end Erdos101.MatrixFork14
#print axioms Erdos101.MatrixFork14.fork_values
