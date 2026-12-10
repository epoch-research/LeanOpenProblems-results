import Submission.FlowerGraph
import Submission.FlowerUltra

namespace Erdos571.Flower
open Function Filter

section
variable {A B : Type} [CommSemiring A] [CommSemiring B]

lemma map_linEval (f : A →+* B) {d : ℕ} (v : Fin d → A) (t : A) :
    f (linEval v t) = linEval (f ∘ v) (f t) := by simp [linEval]

lemma map_indexedColor (f : A →+* B) {r a b : ℕ} (par : CoeffIdx r a b → A)
    (v : Fin (b+b) → A) (w : Fin a) : f (indexedColor par v w) = indexedColor (f ∘ par) (f ∘ v) w := by
  simp only [indexedColor,polyColor,map_sum,map_linEval,comp_apply]
  rfl
end

/-- Not every field in a growing sequence can force arbitrary colors to include an
ever-growing petal packing. -/
lemma not_every_large {r a b : ℕ} (hb : 0 < b) (F : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, CharP (F n) 2] [∀ n, Fintype (F n)] (hc : ∀ n, n < Fintype.card (F n)) :
    ¬ (∀ n, ∀ par : CoeffIdx r a b → F n, ∃ tag, Nonempty (Configuration
      (cellGraph (edgeColor par) tag) r a b (n+1))) := by
  classical
  intro hall
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let K := UltraField U F
  let φ := ultraMap U F
  have : Uncountable K := uncountable_ultraField U F hU hc
  let : Algebra (ZMod 2) K := ZMod.algebra K 2
  obtain ⟨par, hp⟩ := exists_independent_family (ZMod 2) K (CoeffIdx r a b)
  let pars (i) := ultraRep U F (par i)
  choose tag hf using fun n ↦ hall n (fun i ↦ pars i n)
  let cfg (n) := (hf n).some
  let P := (U : Filter ℕ).Product (fun n ↦ Fin (n+1))
  let mk : (∀ n, Fin (n+1)) → P := (↑)
  have hm : Surjective mk := fun x ↦ (@Quotient.mk'_surjective _ ((U : Filter ℕ).productSetoid (fun n ↦ Fin (n+1)))) x
  let rep (p : P) := (hm p).choose
  have hr (p : P) : mk (rep p) = p := (hm p).choose_spec
  have heq (x y) : mk x = mk y ↔ ∀ᶠ n in U, x n = y n := Quotient.eq''
  have : Uncountable P := uncountable_limit U hU (F := fun n ↦ Fin (n+1)) (by simp) mk hm
    fun x y ↦ (heq x y).1
  have hpi (p q : P) (he : ∀ᶠ n in U, rep p n = rep q n) : p = q := by
    rw [← hr p, ← hr q]; exact (heq ..).2 he
  let rootSeq (i : Fin r × Fin b) (n : ℕ) := (cfg n).root i.1 i.2
  let petSeq (p : P) (i : Fin a × Fin b) (n : ℕ) := (cfg n).pet (rep p n) i.1 i.2
  let edgeSeq (z : P × Fin b) (n : ℕ) := (cfg n).edge (rep z.1 n,z.2)
  let pointSeq (z : P × Fin b) (j : Fin (b+b)) (n : ℕ) := edgeKey (edgeSeq z n) j
  let root := φ ∘ rootSeq
  let pet (p) := φ ∘ petSeq p
  let point (x) := φ ∘ pointSeq x
  have Hpet : Injective pet := by
    intro p q h
    apply hpi
    have HH (j : Fin a × Fin b) : ∀ᶠ n in U, petSeq p j n = petSeq q j n :=
      (ultraMap_eq_iff ..).1 (congrFun h j)
    filter_upwards [eventually_all.mpr HH] with n hn
    exact (cfg n).pet_inj <| funext fun i ↦ funext fun j ↦ hn (i,j)
  have Hpt : Injective point := by
    intro x y h
    have HH (j : Fin (b+b)) : ∀ᶠ n in U, pointSeq x j n = pointSeq y j n :=
      (ultraMap_eq_iff ..).1 (congrFun h j)
    have He : ∀ᶠ n in U, (rep x.1 n,x.2) = (rep y.1 n,y.2) := by
      filter_upwards [eventually_all.mpr HH] with n hn
      exact (cfg n).edge_inj ((edgeKey_inj (F n) b) (funext hn))
    exact Prod.ext (hpi _ _ (He.mono fun n hn ↦ (Prod.mk.inj hn).1))
      (He.mono (fun n hn ↦ (Prod.mk.inj hn).2)).exists.choose_spec
  have Hmem (z : P × Fin b) (j : Fin (b+b)) : point z j ∈ Set.range root ∪ Set.range (pet z.1) := by
    let alt := Sum.elim rootSeq (petSeq z.1)
    have HA : ∀ n, ∃ i, alt i n = pointSeq z j n := by
      intro n
      obtain ⟨v,hv,idx,hs⟩ := edgeKey_coord (edgeSeq z n) j
      rcases (cfg n).vertices _ _ hv with ⟨v,rfl⟩ | ⟨v,rfl⟩
      · exact ⟨.inl ⟨v,idx⟩,hs.symm⟩
      · exact ⟨.inr ⟨v,idx⟩,hs.symm⟩
    obtain ⟨j,hj⟩ := (Ultrafilter.eventually_exists_iff (f := U)).1 (Eventually.of_forall HA)
    have HH := (ultraMap_eq_iff ..).mpr hj
    rcases j with j|j
    · exact .inl ⟨j,HH⟩
    · exact .inr ⟨j,HH⟩
  let utag (w : Fin a) := φ (fun n ↦ tag n w)
  have Hcol (z : P × Fin b) : indexedColor par (point z) = utag := by
    ext w
    have hpar : φ ∘ pars = par := funext fun i ↦ ultraMap_rep ..
    rw [← hpar, ← map_indexedColor]
    apply congrArg φ
    funext n
    let ψ := Pi.evalRingHom F n
    change ψ (indexedColor pars (pointSeq z) w) = tag n w
    rw [map_indexedColor]
    exact congrFun (color_of_mem_cell _ <| (cfg n).edge_mem (rep z.1 n,z.2)) w
  exact impossible_flower hb par hp root pet Hpet point Hpt Hmem utag Hcol

/-- Over every sufficiently large field of order `2^j`, one polynomial coloring of
the complete graph on its `b`-vectors simultaneously avoids `t`-petal packings in
*every* color class. -/
lemma exists_color_family (r a b : ℕ) (hb : 0 < b) : ∃ t : ℕ, 0 < t ∧ ∀ᶠ j : ℕ in atTop,
    ∃ par : CoeffIdx r a b → GaloisField 2 (j+1), ∀ tag,
      ¬ Nonempty (Configuration (cellGraph (edgeColor par) tag) r a b t) := by
  classical
  by_contra! h
  have bad (n : ℕ) := frequently_atTop.mp (h (n+1) (by omega)) n
  choose j hj hc using bad
  let F (n : ℕ) := GaloisField 2 (j n + 1)
  let (n : ℕ) : Fintype (F n) := Fintype.ofFinite _
  have hcard (n) : n < Fintype.card (F n) := by
    rw [← Nat.card_eq_fintype_card]
    change n < Nat.card (GaloisField 2 (j n + 1))
    rw [GaloisField.card 2 _ (by omega)]
    exact (Nat.lt_succ_of_le (hj n)).trans Nat.lt_two_pow_self
  exact not_every_large hb F hcard hc

end Erdos571.Flower
