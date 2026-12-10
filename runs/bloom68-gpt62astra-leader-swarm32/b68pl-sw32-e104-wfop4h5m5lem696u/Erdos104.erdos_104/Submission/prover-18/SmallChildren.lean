import FormalConjecturesUtil

/-! # Small occupied children in an additive position split

Heavy tag classes cost few positions. Within light classes the fiber indices
color the marks with `H³` colors, EACH with injectively tagged role rosters.
Thus selecting actual representatives does not require probabilistic sampling.
-/

noncomputable section
namespace Erdos104.SmallChildren
open Finset

variable {A B C E X Y Z : Type*}

def fib (S : Finset A) (f : A→X) [DecidableEq X] (x : X) := S.filter (fun i => f i=x)

private theorem fib_count [DecidableEq X] (S : Finset A) (f : A→X) (D : Finset X) :
    ∑ x∈D,(fib S f x).card ≤ S.card := by
  classical
  exact (sum_card_fiberwise_eq_card_filter S D f).le.trans (card_filter_le ..)

theorem fib_cover [DecidableEq X] (S : Finset A) (f : A→X) (D : Finset X) (h : ∀i∈S,f i∈D) :
    ∑ x∈D,(fib S f x).card = S.card := (card_eq_sum_card_fiberwise h).symm

def big (A : Finset X) (f : X→Y) [DecidableEq Y] (H : ℕ) := (A.image f).filter (fun v => H < (fib A f v).card)

lemma big_card (A : Finset X) (f : X→Y) [DecidableEq Y] (H : ℕ) : H*(big A f H).card ≤ A.card := by
  calc
    _ = ∑ _∈big A f H,H := by simp [mul_comm]
    _ ≤ ∑ x∈big A f H,(fib A f x).card := sum_le_sum fun _ hu => (mem_filter.mp hu).2.le
    _ ≤ _ := fib_count ..

/-- Assign each actual site a local color equal to its index inside its tag fiber. -/
def enumAt (S : Finset A) (i : A) : ℕ := by classical exact if h : i∈S then (S.equivFin ⟨i,h⟩).val else 0

lemma enum_inj (S : Finset A) : Set.InjOn (enumAt S) ↑S := by
  classical
  intro i hi j hj he; simp only [enumAt,dif_pos (show i∈S from hi),dif_pos (show j∈S from hj)] at he
  exact congrArg Subtype.val (S.equivFin.injective (Fin.ext he))

lemma enum_lt (S : Finset A) (i : A) (hi : i∈S) : enumAt S i < S.card := by
  classical simp only [enumAt,dif_pos hi]; exact Fin.isLt _

def loc (S : Finset A) (f : A→X) [DecidableEq X] (i : A) := enumAt (fib S f (f i)) i

lemma loc_conj (S : Finset A) (f : A→X) [DecidableEq X] {i j : A} (hi : i∈S) (hj : j∈S)
    (e : f i=f j) (h : loc S f i=loc S f j) : i=j := by
  unfold loc at h; rw [e] at h
  exact enum_inj (fib S f (f j)) (mem_filter.mpr ⟨hi,e⟩) (mem_filter.mpr ⟨hj,rfl⟩) h

lemma loc_lt (S : Finset A) (f : A→X) [DecidableEq X] {i : A} (hi : i∈S) {H : ℕ} (hb : f i∉big S f H) :
    loc S f i < H := by
  apply (enum_lt (fib S f (f i)) i (mem_filter.mpr ⟨hi,rfl⟩)).trans_le
  exact le_of_not_gt fun h => hb (mem_filter.mpr ⟨mem_image_of_mem f hi,h⟩)

private lemma cap_cover (S : Finset E) (f : E→A) [DecidableEq A] (D : Finset A) (K : ℕ)
    (hf : ∀e∈S,f e∈D) (hK : ∀x∈D, (fib S f x).card ≤ K) : S.card ≤ K*D.card := by
  rw [← fib_cover S f D hf]; exact (sum_le_sum hK).trans (by simp [mul_comm])

private lemma heavy_bound (I : Finset A) (J : Finset B) (x : A→X) (y : B→Y) [DecidableEq X] [DecidableEq Y]
    (T : Finset E) (a : E→A) (b : E→B) (H L n : ℕ) (hI : I.card ≤ n) (hJ : J.card ≤ n)
    (hbm : ∀e∈T, b e∈J)
    (hc : ∀ v, (fib T (fun e => (x (a e), y (b e))) v).card ≤ L) :
    H*(T.filter (fun e => x (a e)∈big I x H)).card ≤ L*n^2 := by
  classical
  let P := big I x H
  let Q := J.image y
  let M := T.filter (fun e => x (a e)∈P)
  let f (e : E) := (x (a e), y (b e))
  have hmap (e : E) (he : e∈M) : f e ∈ P ×ˢ Q :=
    mem_product.mpr ⟨(mem_filter.mp he).2,mem_image_of_mem y (hbm _ (mem_filter.mp he).1)⟩
  have h1 : M.card ≤ L*(P.card*Q.card) := by
    rw [← card_product]; apply cap_cover M f (P ×ˢ Q) L hmap
    intro v _; exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (hc v)
  have hP : H*P.card ≤ n := (big_card I x H).trans hI
  have hQ : Q.card ≤ n := card_image_le.trans hJ
  change H*M.card ≤ _
  calc
    _ ≤ H*(L*(P.card*Q.card)) := Nat.mul_le_mul_left _ h1
    _ = L*((H*P.card)*Q.card) := by ring
    _ ≤ L*n^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hP hQ)

/-- A marked list with three actual unary rosters (the images of a,b,c). -/
structure Roster (A B C E : Type*) where
  M : Finset E
  a : E→A
  b : E→B
  c : E→C

namespace Roster
variable (P : Roster A B C E) [DecidableEq A] [DecidableEq B] [DecidableEq C]

def Aset := P.M.image P.a
def Bset := P.M.image P.b
def Cset := P.M.image P.c

def sub (S : Finset E) := {P with M := S}

def rep (f : A→X) (g : B→Y) (h : C→Z) (j n : ℕ) := ∀ T⊆P.M,
    Set.InjOn f ↑(T.image P.a) → Set.InjOn g ↑(T.image P.b) → Set.InjOn h ↑(T.image P.c) → j*T.card ≤ n^2

lemma loc_on {S : Finset E} {T : Finset A} {a : E→A} {x : A→X} [DecidableEq X] {k : ℕ}
    (h : ∀e∈S, a e∈T ∧ loc T x (a e)=k) : Set.InjOn x ↑(S.image a) := by
  classical
  intro i hi j hj hij; obtain ⟨e,he,rfl⟩ := mem_image.mp hi; obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
  exact loc_conj T x (h _ he).1 (h _ hf).1 hij ((h _ he).2.trans (h _ hf).2.symm)

/-- Any set of marks with bounded multiplicity per occupied tag pair is sparse,
provided every true injective partial roster is sparse. Pair multiplicity need only
be checked on `T`, not the global `P.M`. -/
theorem small (x : A→X) (y : B→Y) (z : C→Z) [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {H L j n : ℕ} (hA : P.Aset.card≤n) (hB : P.Bset.card≤n) (hC : P.Cset.card≤n)
    (T : Finset E) (ht : T⊆P.M)
    (hXY : ∀ v, (fib T (fun e => (x (P.a e),y (P.b e))) v).card ≤ L)
    (hZX : ∀ v, (fib T (fun e => (z (P.c e),x (P.a e))) v).card ≤ L)
    (hrep : P.rep x y z j n) :
    H*j*T.card ≤ (3*j*L+H^4)*n^2 := by
  classical
  let I := P.Aset; let J := P.Bset; let K := P.Cset
  have hA' (e) (he : e∈T) : P.a e∈I := mem_image_of_mem _ (ht he)
  have hB' (e) (he : e∈T) : P.b e∈J := mem_image_of_mem _ (ht he)
  have hC' (e) (he : e∈T) : P.c e∈K := mem_image_of_mem _ (ht he)
  let A' := T.filter (fun e => x (P.a e)∈big I x H)
  let B' := T.filter (fun e => y (P.b e)∈big J y H)
  let C' := T.filter (fun e => z (P.c e)∈big K z H)
  have h₁ : H*A'.card ≤ L*n^2 := heavy_bound I J x y T P.a P.b H L n hA hB hB' hXY
  have h₂ : H*B'.card ≤ L*n^2 := heavy_bound J I y x T P.b P.a H L n hB hA hA' (fun v => by
    apply (card_le_card (t:=fib T (fun e => (x (P.a e),y (P.b e))) v.swap) ?_).trans (hXY _)
    intro e he; obtain ⟨he,hu⟩ := mem_filter.mp he; exact mem_filter.mpr ⟨he,congrArg Prod.swap hu⟩)
  have h₃ : H*C'.card ≤ L*n^2 := heavy_bound K I z x T P.c P.a H L n hC hA hA' hZX
  let M := T \ (A' ∪ B' ∪ C')
  have hm (e : E) (he : e∈M) : e∈T ∧ x (P.a e)∉big I x H ∧ y (P.b e)∉big J y H ∧ z (P.c e)∉big K z H := by
    have h := (mem_sdiff.mp he).1
    simp [M,A',B',C',h] at he
    exact ⟨h,he⟩
  let f (e:E) := (loc I x (P.a e),loc J y (P.b e),loc K z (P.c e))
  let D := range H ×ˢ (range H ×ˢ range H)
  have hD (e) (he : e∈M) : f e∈D := by
    obtain ⟨he,hi,hj,hk⟩ := hm e he
    exact mem_product.mpr ⟨mem_range.mpr (loc_lt _ _ (hA' e he) hi),mem_product.mpr
      ⟨mem_range.mpr (loc_lt _ _ (hB' e he) hj),mem_range.mpr (loc_lt _ _ (hC' e he) hk)⟩⟩
  have hquota (u) : j*(fib M f u).card ≤ n^2 := by
    apply hrep _ (fun e he => ht (hm _ (mem_filter.mp he).1).1)
    · apply loc_on (k:=u.1); intro e he; obtain ⟨he,hu⟩ := mem_filter.mp he
      exact ⟨hA' _ (hm _ he).1,congrArg Prod.fst hu⟩
    · apply loc_on (k:=u.2.1); intro e he; obtain ⟨he,hu⟩ := mem_filter.mp he
      exact ⟨hB' _ (hm _ he).1,congrArg (fun v => v.2.1) hu⟩
    · apply loc_on (k:=u.2.2); intro e he; obtain ⟨he,hu⟩ := mem_filter.mp he
      exact ⟨hC' _ (hm _ he).1,congrArg (fun v => v.2.2) hu⟩
  have hlight : j*M.card ≤ H^3*n^2 := by
    rw [← fib_cover M f D hD,mul_sum]; exact (sum_le_sum fun u _ => hquota u).trans (by simp [D]; ring_nf; rfl)
  have ha : T ⊆ M ∪ (A' ∪ B' ∪ C') := by intro e he; by_cases hb : e∈(A' ∪ B' ∪ C') <;> simp_all only [M,mem_union,mem_sdiff] <;> tauto
  have hsum : T.card ≤ M.card+A'.card+B'.card+C'.card := by
    have h := card_le_card ha; have h1 := card_union_le M (A'∪B'∪C'); have h2 := card_union_le (A'∪B') C'; have h3 := card_union_le A' B'; omega
  nlinarith only [Nat.mul_le_mul_left (H*j) hsum,Nat.mul_le_mul_left H hlight,
    Nat.mul_le_mul_left j h₁,Nat.mul_le_mul_left j h₂,Nat.mul_le_mul_left j h₃]

end Roster
end Erdos104.SmallChildren
