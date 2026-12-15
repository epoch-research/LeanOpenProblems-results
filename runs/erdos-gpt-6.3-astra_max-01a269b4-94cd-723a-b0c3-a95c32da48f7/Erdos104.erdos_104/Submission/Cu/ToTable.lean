import Submission.Cu.Finite

/-! From arbitrarily large finite circle grids to an uncountable table. -/

noncomputable section
namespace Erdos104.Cu
namespace Ultr

open Filter
open scoped ComplexConjugate

/-- The ultrapower of the complex numbers along the hyperfilter. -/
abbrev K := Germ (hyperfilter ℕ : Filter ℕ) ℂ

theorem charZero : CharZero K where
  cast_injective _ _ h := Nat.cast_injective (R := ℂ)
    ((Germ.const_inj (l := (hyperfilter ℕ : Filter ℕ))).mp h)

theorem uncountable : Uncountable K := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have hinj : Function.Injective (Germ.const : ℂ → K) := fun _ _ h => Germ.const_inj.mp h
  exact hinj.uncountable

open Polynomial in
/-- Lift a polynomial to the sequence ring. Its monic leading term survives at
almost every index, so we can take roots of the corresponding specializations. -/
theorem algClosed : IsAlgClosed K := by
  apply IsAlgClosed.of_exists_root
  intro p hm hi
  let π : (ℕ → ℂ) →+* K := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)
  have hπ : Function.Surjective π := Quot.exists_rep
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective π hπ p
  let d := (q.map π).natDegree
  have hd : 0 < (d : WithBot ℕ) := by
    rw [← degree_eq_natDegree hm.ne_zero]
    exact degree_pos_of_irreducible hi
  have hcoeff : ∀ᶠ n in hyperfilter ℕ, q.coeff d n = 1 := by
    have h1 : π (q.coeff d) = 1 := by rw [← coeff_map]; exact hm.coeff_natDegree
    exact Germ.coe_eq.mp h1
  let ev : ℕ → (ℕ → ℂ) →+* ℂ := Pi.evalRingHom (fun _ => ℂ)
  let f : ℕ → ℂ := fun n => Classical.epsilon (q.map (ev n)).IsRoot
  refine ⟨π f, ?_⟩
  rw [eval_map_apply]
  apply Germ.coe_eq.mpr
  filter_upwards [hcoeff] with n hn
  have hn' : (q.map (ev n)).coeff d ≠ 0 := by
    rw [coeff_map]
    exact ne_zero_of_eq_one hn
  have hr : (q.map (ev n)).IsRoot (f n) := Classical.epsilon_spec
    (IsAlgClosed.exists_root _ (hd.trans_le (le_degree_of_ne_zero hn')).ne')
  have he := hr.eq_zero
  rw [show f n = ev n f from rfl, eval_map_apply] at he
  exact he

/-- Complex conjugation acts on the germs termwise. -/
theorem conj_invol : Function.Involutive (Germ.map (conj : ℂ → ℂ) : K → K) := by
  intro x
  induction x using Germ.inductionOn with
  | h f => exact Germ.coe_eq.mpr (Eventually.of_forall fun n => star_star (f n))

def st : K ≃+* K where
  toFun := Germ.map conj
  invFun := Germ.map conj
  left_inv := conj_invol
  right_inv := conj_invol
  map_add' x y := Germ.inductionOn₂ x y fun f g =>
    Germ.coe_eq.mpr (Eventually.of_forall fun n => map_add conj (f n) (g n))
  map_mul' x y := Germ.inductionOn₂ x y fun f g =>
    Germ.coe_eq.mpr (Eventually.of_forall fun n => map_mul conj (f n) (g n))

/-- The two isotropic coordinates of a real point. -/
def coords (p : Point) : Pt ℂ :=
  let z : ℂ := ⟨p.1, p.2⟩
  (z, conj z)

theorem coords_onC {a p : Point} (h : eqOne a p) : onC (coords a) (coords p) := by
  unfold eqOne at h
  unfold onC
  apply Complex.ext <;>
    simp only [coords, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  · linear_combination h
  · ring

theorem coords_delta {p a b : Point} (h : tr p a b) :
    deltaN (coords p) (coords a) (coords b) ≠ 0 := by
  intro he
  have hi := congrArg Complex.im he
  simp only [deltaN, coords, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.zero_im] at hi
  apply h
  linear_combination hi / 2

/-- Form both coordinate germs of a sequence of real points. -/
def lift (p : ℕ → Point) : Pt K :=
  (Germ.ofFun fun n => (coords (p n)).1, Germ.ofFun fun n => (coords (p n)).2)

theorem lift_swaps (p : ℕ → Point) : swaps st (lift p) := ⟨rfl, conj_invol (lift p).1⟩

theorem lift_eq {p q : ℕ → Point} (h : lift p = lift q) :
    ∀ᶠ n in hyperfilter ℕ, p n = q n := by
  have h1 : ∀ᶠ n in hyperfilter ℕ, (coords (p n)).1 = (coords (q n)).1 :=
    Germ.coe_eq.mp (congrArg Prod.fst h)
  exact h1.mono fun _ he => Prod.ext (congrArg Complex.re he) (congrArg Complex.im he)

theorem lift_onC {a p : ℕ → Point} (h : ∀ᶠ n in hyperfilter ℕ, eqOne (a n) (p n)) :
    onC (lift a) (lift p) :=
  Germ.coe_eq.mpr (h.mono fun _ hn => coords_onC hn)

theorem lift_delta {p a b : ℕ → Point} (h : ∀ᶠ n in hyperfilter ℕ, tr (p n) (a n) (b n)) :
    deltaN (lift p) (lift a) (lift b) ≠ 0 := by
  intro he
  have h0 : ∀ᶠ n in hyperfilter ℕ, deltaN (coords (p n)) (coords (a n)) (coords (b n)) = 0 :=
    Germ.coe_eq.mp he
  obtain ⟨_, ht, hz⟩ := (h.and h0).exists
  exact coords_delta ht hz

theorem lift_cell {p a b c : ℕ → Point}
    (h : ∀ᶠ n in hyperfilter ℕ, Regular (p n) (a n) (b n) (c n)) :
    Cell (lift p) (lift a) (lift b) (lift c) where
  ia := lift_onC (h.mono fun _ hn => hn.ia)
  ib := lift_onC (h.mono fun _ hn => hn.ib)
  ic := lift_onC (h.mono fun _ hn => hn.ic)
  ab := lift_delta (h.mono fun _ hn => hn.ab)
  bc := lift_delta (h.mono fun _ hn => hn.bc)
  ca := lift_delta (h.mono fun _ hn => hn.ca)

/-- Binary sequences, with the first `n` bits used at stage `n`. -/
abbrev Index := Set ℕ

theorem uncountableIndex : Uncountable Index :=
  uncountable_iff_forall_not_surjective.mpr Function.cantor_surjective

abbrev size (n : ℕ) := Fintype.card (Set (Fin n))

def code (n : ℕ) (x : Index) : Fin (size n) :=
  Fintype.equivFin (Set (Fin n)) ((fun i : Fin n => i.val) ⁻¹' x)

theorem code_eq (x y : Index) :
    ∀ᶠ n in hyperfilter ℕ, code n x = code n y → x = y := by
  by_cases h : x = y
  · exact Eventually.of_forall fun _ _ => h
  obtain ⟨m, hm⟩ := not_forall.mp (mt Set.ext h)
  filter_upwards [(eventually_gt_atTop m).filter_mono Nat.hyperfilter_le_atTop] with n hn he
  have he' := (Fintype.equivFin (Set (Fin n))).injective he
  exact (hm (Set.ext_iff.mp he' ⟨m, hn⟩)).elim

/-- On each fixed finite family the prefix codes are eventually injective. -/
theorem code_injOn (s : Finset Index) : ∀ᶠ n in hyperfilter ℕ, Set.InjOn (code n) s := by
  have h : ∀ᶠ n in hyperfilter ℕ, ∀ x ∈ s, ∀ y ∈ s, code n x = code n y → x = y :=
    s.eventually_all.mpr fun x _ => s.eventually_all.mpr fun y _ => code_eq x y
  exact h.mono fun _ hn x hx y hy => hn x hx y hy

def encode (n : ℕ) (s : Finset Index) : Finset (Fin (size n)) := s.image (code n)

theorem encode_eq {s t : Finset Index}
    (h : ∀ᶠ n in hyperfilter ℕ, encode n s = encode n t) : s = t := by
  classical
  obtain ⟨_, hi, he⟩ := ((code_injOn (s ∪ t)).and h).exists
  exact (Finset.image_eq_image_iff_of_injOn hi Finset.subset_union_left
    Finset.subset_union_right).mp he

theorem encode_disjoint {s t : Finset Index} (h : Disjoint s t) :
    ∀ᶠ n in hyperfilter ℕ, Disjoint (encode n s) (encode n t) := by
  classical
  filter_upwards [code_injOn (s ∪ t)] with n hn
  rw [Finset.coe_union] at hn
  unfold encode
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.image_inter_of_injOn _ _ hn,
    Finset.disjoint_iff_inter_eq_empty.mp h, Finset.image_empty]

theorem centers_injective {A : ∀ n, Finset (Fin (size n)) → Point}
    (hA : ∀ n, Function.Injective (A n)) :
    Function.Injective (fun s => lift fun n => A n (encode n s)) := by
  intro s t he
  exact encode_eq ((lift_eq he).mono fun n hn => hA n hn)

/-- Use the grid with one index per binary string of length `n` at stage `n`.
Only pairs which are eventually disjoint are used for the cell and uniqueness laws. -/
def table (h : ∀ n, Grid n) : Table K Index := by
  choose A B C P da db dc dp reg using fun n => h (size n)
  refine {
    st := st
    invol := conj_invol
    A := fun i => lift fun n => A n (encode n i)
    B := fun j => lift fun n => B n (encode n j)
    C := fun r => lift fun n => C n (encode n r)
    P := fun i j => lift fun n => P n (encode n i) (encode n j)
    sa := fun _ => lift_swaps _
    sb := fun _ => lift_swaps _
    sc := fun _ => lift_swaps _
    sp := fun _ _ _ => lift_swaps _
    da := centers_injective da
    db := centers_injective db
    dc := centers_injective dc
    dp := ?_
    cell := ?_ }
  · intro i j m r hij hmr he
    have hpair : ∀ᶠ n in hyperfilter ℕ, encode n i = encode n m ∧ encode n j = encode n r := by
      filter_upwards [encode_disjoint hij, encode_disjoint hmr, lift_eq he] with n hd hd' hn
      exact dp n _ _ _ _ hd hd' hn
    exact ⟨encode_eq (eventually_and.mp hpair).1, encode_eq (eventually_and.mp hpair).2⟩
  · intro i j hij dec
    apply lift_cell
    filter_upwards [encode_disjoint hij] with n hn
    unfold encode
    rw [Finset.image_union]
    exact reg n _ _ hn

end Ultr

theorem toTable (h : ∀ n, Grid n)
    (ht : ∀ (K ι : Type) [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K] [Uncountable ι],
      Table K ι → False) : False :=
  @ht Ultr.K Ultr.Index _ Ultr.charZero Ultr.algClosed Ultr.uncountable Ultr.uncountableIndex
    (Ultr.table h)

end Erdos104.Cu
