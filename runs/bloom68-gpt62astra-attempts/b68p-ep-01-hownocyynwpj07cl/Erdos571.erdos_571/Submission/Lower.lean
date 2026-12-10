import Submission.Interfaces

/-!
# Finite-field lower bound for powers of a rooted scheme

The bipartite host is parametrized by its left point and its right tail. Its right head is
prescribed by polynomials in that site. Elimination gives a constraint for each orientation
and output coordinate on a small power; simultaneous grid avoidance prevents a large power.
-/

open SimpleGraph Finset MvPolynomial
open scoped Classical

namespace Erdos571.Work
namespace LowerAux
noncomputable section

/-- Coordinate indices of a site: all coordinates on the left, and just the tail on the right. -/
abbrev Site (D L : Type) := D ⊕ L
abbrev Box (D L : Type) (m : ℕ) := Site D L → Fin (m+1)
abbrev Points (D K : Type) := Bool × (D → K)

variable {D H L K : Type} {m : ℕ}

/-- Monomials indexed by the box are used both for the edge list and the formal matrix. -/
def mon [Fintype D] [Fintype L] [CommSemiring K]
    (p : Site D L → K) (t : Box D L m) : K := ∏ j, p j ^ (t j).val

def headVal [Fintype D] [Fintype L] [CommSemiring K]
    (c : H × Box D L m → K) (p : Site D L → K) (h : H) : K :=
  ∑ t, mon p t * c (h,t)

def leftPt (p : Site D L → K) : Points D K := (false, fun j => p (.inl j))

def rightPt [Fintype D] [Fintype L] [CommSemiring K]
    (split : H ⊕ L ≃ D) (c : H × Box D L m → K) (p : Site D L → K) : Points D K :=
  (true, fun j => Sum.elim (headVal c p) (fun l => p (.inr l)) (split.symm j))

@[simp] theorem rightPt_head [Fintype D] [Fintype L] [CommSemiring K]
    (split : H ⊕ L ≃ D) (c : H × Box D L m → K) (p : Site D L → K) (h : H) :
    (rightPt split c p).2 (split (.inl h)) = headVal c p h := by simp [rightPt]

@[simp] theorem rightPt_tail [Fintype D] [Fintype L] [CommSemiring K]
    (split : H ⊕ L ≃ D) (c : H × Box D L m → K) (p : Site D L → K) (l : L) :
    (rightPt split c p).2 (split (.inr l)) = p (.inr l) := by simp [rightPt]

def host [Fintype D] [Fintype L] [CommSemiring K]
    (split : H ⊕ L ≃ D) (c : H × Box D L m → K) : SimpleGraph (Points D K) :=
  listed leftPt (rightPt split c)

theorem left_ne_right [Fintype D] [Fintype L] [CommSemiring K]
    (split : H ⊕ L ≃ D) (c : H × Box D L m → K) (p q : Site D L → K) :
    leftPt p ≠ rightPt split c q := fun h => Bool.false_ne_true (congrArg Prod.fst h)

/-- The two endpoints recover their site, even after forgetting edge order. -/
theorem card_edges [Fintype D] [Fintype L] [CommSemiring K] [Fintype K]
    (split : H ⊕ L ≃ D) (c : H × Box D L m → K) [Fintype (host split c).edgeSet] :
    (host split c).edgeFinset.card = Fintype.card K ^ (Fintype.card D + Fintype.card L) := by
  classical
  let edge (p : Site D L → K) : (host split c).edgeSet :=
    ⟨s(leftPt p, rightPt split c p), left_ne_right split c p p, p, .inl ⟨rfl,rfl⟩⟩
  have hinj : Function.Injective edge := by
    intro p q h
    have he : s(leftPt p, rightPt split c p) = s(leftPt q, rightPt split c q) :=
      congrArg Subtype.val h
    rcases Sym2.eq_iff.mp he with ⟨hl, hr⟩ | ⟨hl, _⟩
    · funext j
      cases j with
      | inl i => exact congrArg (fun v : Points D K => v.2 i) hl
      | inr l => simpa only [rightPt_tail] using congrArg (fun v : Points D K => v.2 (split (.inr l))) hr
    · exact (left_ne_right split c p q hl).elim
  have hsurj : Function.Surjective edge := by
    rintro ⟨E, hE⟩
    induction E using Sym2.ind with
    | _ u v =>
      obtain ⟨_, p, hp⟩ := (show (host split c).Adj u v from hE)
      rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨p,rfl⟩
      · exact ⟨p, Subtype.ext Sym2.eq_swap⟩
  rw [edgeFinset_card, ← Fintype.card_congr (Equiv.ofBijective edge ⟨hinj,hsurj⟩)]
  simp [Site]

/-- The orientation specifies which endpoint goes to the left host part. -/
def leftEnd (J : Scheme) : Bool → J.E → J.V
  | false => J.src
  | true => J.dst

def rightEnd (J : Scheme) : Bool → J.E → J.V
  | false => J.dst
  | true => J.src

theorem ends_injective (J : Scheme) (o : Bool) :
    Function.Injective (fun i => (leftEnd J o i, rightEnd J o i)) := by
  cases o
  · exact J.simple
  · intro i i' h
    exact J.simple (congrArg Prod.swap h)

/-- An oriented placement exhibits a host edge site for every scheme edge. -/
def Fits (J : Scheme) (o : Bool) [Fintype D] [Fintype L] [CommSemiring K]
    (split : H ⊕ L ≃ D) (c : H × Box D L m → K) (f : J.V → Points D K) : Prop :=
  ∀ i, ∃ p, f (leftEnd J o i) = leftPt p ∧ f (rightEnd J o i) = rightPt split c p

/-- Which vertex coordinate supplies a given site coordinate of edge `i`? -/
def siteVar (J : Scheme) (o : Bool) (split : H ⊕ L ≃ D) (i : J.E) : Site D L → J.V × D :=
  Sum.elim (fun j => (leftEnd J o i, j)) (fun l => (rightEnd J o i, split (.inr l)))

/-- For a fixed orientation and output coordinate, eliminate the vertex variables.
Every injective placement gives distinct sites: a common site determines both endpoints.
Consequently the interpolation law supplies precisely the full row rank required by elimination. -/
theorem obstruction (elim : ElimLaw) (interp : InterpLaw) (J : Scheme) {Z : Type}
    [Fintype D] [Fintype H] [Fintype L] [Fintype Z] (split : H ⊕ L ≃ D)
    (role : Z → J.V) (o : Bool) (j : D) (hm : Fintype.card J.E ≤ m)
    (hdim : Fintype.card (J.V × D) + Fintype.card H * (Fintype.card (Box D L m) - Fintype.card J.E) <
      Fintype.card H * Fintype.card (Box D L m) + Fintype.card Z) :
    ∃ P : MvPolynomial ((H × Box D L m) ⊕ Z) BaseField, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra BaseField K] (c : H × Box D L m → K)
        (f : J.V ↪ Points D K), Fits J o split c f →
          aeval (Sum.elim c (fun z => (f (role z)).2 j)) P = 0 := by
  classical
  let M (i : J.E) (t : Box D L m) : MvPolynomial (J.V × D) BaseField :=
    mon (fun l => X (siteVar J o split i l)) t
  let rhs (h : H) (i : J.E) : MvPolynomial (J.V × D) BaseField := X (rightEnd J o i, split (.inl h))
  let out (z : Z) : MvPolynomial (J.V × D) BaseField := X (role z, j)
  obtain ⟨P, hne, hP⟩ := elim (J.V × D) H (Box D L m) J.E Z hdim M rhs out
  refine ⟨P, hne, ?_⟩
  intro K _ _ c f hfit
  choose p hl hr using hfit
  have hp : Function.Injective p := by
    intro i i' h
    apply ends_injective J o
    exact Prod.ext (f.injective (by rw [hl i, hl i', h])) (f.injective (by rw [hr i, hr i', h]))
  let x (v : J.V × D) : K := (f v.1).2 v.2
  have hx (i : J.E) (l : Site D L) : x (siteVar J o split i l) = p i l := by
    cases l with
    | inl d => change (f (leftEnd J o i)).2 d = _; rw [hl]; rfl
    | inr l => change (f (rightEnd J o i)).2 (split (.inr l)) = _; rw [hr, rightPt_tail]
  have hM (i : J.E) (t : Box D L m) : aeval x (M i t) = mon (p i) t := by
    simp only [M, mon, map_prod, map_pow, aeval_X, hx]
  have hsurj : Function.Surjective (fun (u : Box D L m → K) (i : J.E) => ∑ t, aeval x (M i t) * u t) := by
    simp only [hM]
    convert! interp (Site D L) J.E K m hm ⟨p,hp⟩ using 1
    funext u i
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext; simp
  have heq (h : H) (i : J.E) : ∑ t, aeval x (M i t) * c (h,t) = aeval x (rhs h i) := by
    simp only [hM, rhs, aeval_X]
    change headVal c (p i) h = (f (rightEnd J o i)).2 (split (.inl h))
    rw [hr, rightPt_head]
  simpa only [out, aeval_X] using hP K x c hsurj heq

/- Dimensions for the small power. -/

abbrev Axis (F : Rooted) := Fin (b F)
abbrev Head (F : Rooted) := Fin (a F)
abbrev Tail (F : Rooted) := Fin (b F - a F)
abbrev small (F : Rooted) := b F * Fintype.card (Roots F) + 1
abbrev degreeBound (F : Rooted) := b F * small F
abbrev CoeffIx (F : Rooted) := Head F × Box (Axis F) (Tail F) (degreeBound F)
def splitting (F : Rooted) (hab : a F ≤ b F) : Head F ⊕ Tail F ≃ Axis F :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_of_le hab])

theorem card_rows (F : Rooted) (s : ℕ) : Fintype.card (powScheme F s).E = b F * s := by
  change Fintype.card (F.E × Fin s) = _
  simp only [Fintype.card_prod, Fintype.card_fin, b]

theorem card_vars (F : Rooted) (s : ℕ) : Fintype.card ((powScheme F s).V × Axis F) =
    (Fintype.card (Roots F) + a F * s) * b F := by
  change Fintype.card ((Roots F ⊕ (Inside F × Fin s)) × Fin (b F)) = _
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, a]

theorem rows_le_box [Fintype D] [Fintype L] (d : D) : m ≤ Fintype.card (Box D L m) := by
  have h := Fintype.card_le_of_injective (fun u : Fin (m+1) => fun _ : Site D L => u)
    (fun _ _ eq => congrFun eq (.inl d))
  exact (Nat.le_succ m).trans (by simpa only [Fintype.card_fin] using h)

theorem dim_arithmetic {a b r s n : ℕ} (hs : b*r < s) (hn : b*s ≤ n) :
    (r+a*s)*b + a*(n-b*s) < a*n+s := by
  have h : a*(n-b*s) + a*(b*s) = a*n := by rw [← Nat.mul_add, Nat.sub_add_cancel hn]
  calc
    _ = a*(n-b*s) + a*(b*s) + b*r := by ring
    _ < _ := by rw [h]; omega

theorem small_obstruction (elim : ElimLaw) (interp : InterpLaw) (F : Rooted) (ha : 0 < a F)
    (hab : a F ≤ b F) (v : Inside F) (d : Bool × Axis F) :
    ∃ P : MvPolynomial (CoeffIx F ⊕ Fin (small F)) BaseField, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra BaseField K] (c : CoeffIx F → K)
        (f : PowV F (small F) ↪ Points (Axis F) K), Fits (powScheme F (small F)) d.1 (splitting F hab) c f →
          aeval (Sum.elim c (fun i => (f (.inr (v,i))).2 d.2)) P = 0 := by
  apply obstruction elim interp (powScheme F (small F)) (splitting F hab) (fun i => .inr (v,i)) d.1 d.2
  · exact (card_rows F _).le
  · rw [card_vars, card_rows, Fintype.card_fin, Fintype.card_fin]
    exact dim_arithmetic (Nat.lt_succ_self _) (rows_le_box (D := Axis F) ⟨0, ha.trans_le hab⟩)

/-- Color in the host after applying orientation `o` to the scheme coloring. -/
def color : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

theorem orient (J : Scheme) [Fintype D] [Fintype L] [CommSemiring K]
    {split : H ⊕ L ≃ D} {c : H × Box D L m → K} (hJ : J.Rigid)
    (f : J.graph.Copy (host split c)) :
    ∃ o, (∀ v, (f v).1 = color o (J.side v)) ∧ Fits J o split c f := by
  have adj (i : J.E) : (host split c).Adj (f (J.src i)) (f (J.dst i)) :=
    f.toHom.map_adj (J.graph_adj_src_dst i)
  have hdiff (i : J.E) : (f (J.src i)).1 ≠ (f (J.dst i)).1 := by
    obtain ⟨_, p, ⟨hs,hd⟩ | ⟨hs,hd⟩⟩ := adj i
    · rw [← hs, ← hd]; exact Bool.false_ne_true
    · rw [← hs, ← hd]; exact Bool.false_ne_true.symm
  obtain ⟨o, ho⟩ : ∃ o, ∀ v, (f v).1 = color o (J.side v) := by
    rcases hJ (fun v => (f v).1) hdiff with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  refine ⟨o, ho, ?_⟩
  intro i
  have hl : (f (leftEnd J o i)).1 = false := by
    rw [ho]; cases o <;> simp [leftEnd, color, J.src_side, J.dst_side]
  have hedge : (host split c).Adj (f (leftEnd J o i)) (f (rightEnd J o i)) := by
    cases o
    · exact adj i
    · exact (adj i).symm
  obtain ⟨_, p, h | h⟩ := hedge
  · exact ⟨p,h.1.symm,h.2.symm⟩
  · have he : true = false := (congrArg Prod.fst h.2).trans hl
    cases he

/-- Coordinate pigeonhole for an injective family of points. -/
def values {I : Type} [Fintype I] (y : I → D → K) (j : D) : Finset K :=
  univ.image (fun i => y i j)

theorem many_values {I : Type} [Fintype I] [Fintype D] {T : ℕ}
    (y : I → D → K) (hy : Function.Injective y) (hbig : T ^ Fintype.card D < Fintype.card I) :
    ∃ j, T ≤ (values y j).card := by
  classical
  by_contra! h
  let w (i : I) (j : D) : ↥(values y j) := ⟨y i j, mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hw : Function.Injective w := by
    intro i i' eq
    apply hy
    funext j
    exact congrArg Subtype.val (congrFun eq j)
  have hcard := Fintype.card_le_of_injective w hw
  rw [Fintype.card_pi] at hcard
  simp only [Fintype.card_coe] at hcard
  have hle : ∏ j, (values y j).card ≤ ∏ _j : D, T := prod_le_prod' (fun j _ => (h j).le)
  exact hbig.not_ge (hcard.trans (by simpa using hle))

/-- Select copies while fixing roots and retaining every nonroot role. -/
def copyVerts (F : Rooted) {s t : ℕ} (sel : Fin s ↪ Fin t) : PowV F s ↪ PowV F t :=
  (Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).prodMap sel)

@[simp] theorem copyVerts_lift (F : Rooted) {s t : ℕ} (sel : Fin s ↪ Fin t) (i : Fin s) (v : F.V) :
    copyVerts F sel (liftV F i v) = liftV F (sel i) v := by
  by_cases h : F.root v = true <;> simp only [liftV, h, ↓reduceDIte] <;> rfl

theorem restrictFits (F : Rooted) {s t : ℕ} (sel : Fin s ↪ Fin t) {o : Bool}
    [Fintype D] [Fintype L] [CommSemiring K] {split : H ⊕ L ≃ D} {c : H × Box D L m → K}
    {f : PowV F t → Points D K} (hfit : Fits (powScheme F t) o split c f) :
    Fits (powScheme F s) o split c (fun v => f (copyVerts F sel v)) := by
  rintro ⟨e,i⟩
  cases o <;> simpa only [powScheme, leftEnd, rightEnd, copyVerts_lift] using hfit (e, sel i)

/-- Simultaneous avoidance, with a single fixed forbidden power for all large binary fields. -/
theorem free_hosts (elim : ElimLaw) (grid : GridLaw) (interp : InterpLaw)
    (F : Rooted) (ha : 0 < a F) (hab : a F ≤ b F) (rigid : ∀ t, 0 < t → (powScheme F t).Rigid) :
    ∃ T : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra BaseField K], T ≤ Fintype.card K →
      ∃ c : CoeffIx F → K, (powScheme F (T ^ b F + 1)).graph.Free (host (splitting F hab) c) := by
  classical
  obtain ⟨v⟩ : Nonempty (Inside F) := Fintype.card_pos_iff.mp ha
  choose P hne hP using small_obstruction elim interp F ha hab v
  obtain ⟨T, hT⟩ := grid (Bool × Axis F) (CoeffIx F) (Fin (small F)) P hne
  refine ⟨T, ?_⟩
  intro K _ _ _ hsize
  obtain ⟨c, hc⟩ := hT K hsize
  refine ⟨c, ?_⟩
  rintro ⟨f⟩
  let t := T ^ b F + 1
  obtain ⟨o, hcol, hfit⟩ := orient (powScheme F t) (rigid t (Nat.succ_pos _)) f
  let y (i : Fin t) := (f (.inr (v,i))).2
  have hy : Function.Injective y := by
    intro i i' h
    have htag : (f (.inr (v,i))).1 = (f (.inr (v,i'))).1 :=
      (hcol (.inr (v,i))).trans (hcol (.inr (v,i'))).symm
    have he := f.injective (Prod.ext htag h)
    exact (Prod.mk.inj (Sum.inr.inj he)).2
  obtain ⟨j, hj⟩ := many_values y hy (T := T) (by simp [t, Axis])
  obtain ⟨z, hz, hnz⟩ := hc (o,j) (values y j) hj
  have hchoice (i : Fin (small F)) : ∃ d, y d j = z i := by
    obtain ⟨d, _, hd⟩ := mem_image.mp (hz i)
    exact ⟨d, hd⟩
  choose pick hpick using hchoice
  let sel : Fin (small F) ↪ Fin t := ⟨pick, fun i i' h =>
    z.injective ((hpick i).symm.trans ((congrArg (fun d => y d j) h).trans (hpick i')))⟩
  let g := (copyVerts F sel).trans f.toEmbedding
  have hzero := hP (o,j) K c g (restrictFits F sel hfit)
  have hout : (fun i => (g (.inr (v,i))).2 j) = z := funext hpick
  exact hnz (by simpa only [hout] using hzero)

end
end LowerAux

open LowerAux in
/-- The finite-field extremal lower bound holds for rigid powers of a rooted scheme. -/
theorem lowerFinite (elim : ElimLaw) (grid : GridLaw) (interp : InterpLaw) : LowerFiniteLaw := by
  classical
  intro F ha hab rigid
  obtain ⟨T, hT⟩ := free_hosts elim grid interp F ha hab rigid
  refine ⟨T ^ b F + 1, Nat.succ_pos _, T + 1, ?_⟩
  intro k hk
  let K := GaloisField 2 k
  let : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 k (by omega)
  have hsize : T ≤ Fintype.card K := by
    rw [hcard]
    exact (show T ≤ k by omega).trans Nat.lt_two_pow_self.le
  obtain ⟨c, hfree⟩ := hT K hsize
  have hexp : b F + (b F - a F) = 2 * b F - a F := by omega
  simpa only [card_edges, Points, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_fin, hcard, hexp] using card_edgeFinset_le_extremalNumber hfree

end Erdos571.Work
