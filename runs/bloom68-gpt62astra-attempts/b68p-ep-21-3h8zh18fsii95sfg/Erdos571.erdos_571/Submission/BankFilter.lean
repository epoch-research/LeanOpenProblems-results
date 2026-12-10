import Submission.BankCount
/-!
# Removing the heavy segments of a single length

All images and endpoint fibers below refer to **one fixed position** in the
current family. Multiplicity bounds of shorter lengths pass to these images
by composition of segments.
-/
namespace TurEx.Bank
open Finset SimpleGraph
open scoped Classical

variable {W : Type} {k j s B : ℕ}

/-- Simple paths restrict to simple segments. -/
theorem ok_segment {p : Word W k} {G : SimpleGraph W} (hp : p.ok G) {i : ℕ}
    (hi : i+j ≤ k) : (seg p i j hi).ok G := by
  constructor
  · intro a b h
    exact Fin.ext (Nat.add_left_cancel (show i+a.val = i+b.val from congrArg Fin.val (hp.1 h)))
  · intro t
    exact hp.2 ⟨i+t.val, by have := t.isLt; omega⟩

variable [Fintype W]

/-- At length one the ordered endpoints determine the word. -/
theorem bounded_one (A : Finset (Word W k)) : BoundedSeg A 1 1 := by
  intro i hi xy
  apply card_le_one.mpr
  intro p hp q hq
  have he := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  funext t; fin_cases t
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

/-- Bounds persist when paths are removed or the bound is increased. -/
theorem bounded_mono {A A' : Finset (Word W k)} (hsub : A' ⊆ A) {B' : ℕ}
    (hBB : B ≤ B') (hb : BoundedSeg A s B) : BoundedSeg A' s B' := by
  intro i hi xy
  exact (card_le_card (filter_subset_filter _ (image_subset_image hsub))).trans ((hb i hi xy).trans hBB)

/-- A subfamily of the segments at position `i` inherits all shorter bounds
from the original position offset by `i`. -/
theorem bounded_inside {i : ℕ} (hi : i+j ≤ k) {A : Finset (Word W k)}
    {S : Finset (Word W j)} (hs : S ⊆ A.image (fun p ↦ seg p i j hi))
    (hb : BoundedSeg A s B) : BoundedSeg S s B := by
  intro r hr xy
  have houter : (i+r)+s ≤ k := by omega
  apply (card_le_card ?_).trans (hb (i+r) houter xy)
  intro u hu
  obtain ⟨hu',he⟩ := mem_filter.mp hu
  obtain ⟨v,hv,hvu⟩ := mem_image.mp hu'
  obtain ⟨p,hp,hpv⟩ := mem_image.mp (hs hv)
  refine mem_filter.mpr ⟨mem_image.mpr ⟨p,hp,?_⟩,he⟩
  rw [← hvu, ← hpv]
  funext t; change p _ = p _; apply congrArg p; exact Fin.ext (Nat.add_assoc i r t.val)

omit [Fintype W] in
/-- Union of the endpoint fibers of `T` whose sizes are at least `M`. -/
noncomputable def rich (T : Finset (Word W j)) (M : ℕ) : Finset (Word W j) :=
  T.filter (fun q ↦ M ≤ (T.filter (fun r ↦ ends r = ends q)).card)

omit [Fintype W] in
/-- Keeping the entire endpoint class preserves its multiplicity. -/
theorem rich_fiber {T : Finset (Word W j)} {M : ℕ} {q : Word W j} (hq : q ∈ rich T M) :
    M ≤ ((rich T M).filter (fun r ↦ ends r = ends q)).card := by
  have hcnt := (mem_filter.mp hq).2
  apply hcnt.trans (card_le_card ?_)
  intro r hr
  obtain ⟨hr,he⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,by simpa only [he] using hcnt⟩,he⟩

omit [Fintype W] in
private theorem light_fiber {S T : Finset (Word W j)} {M : ℕ} (hsub : S ⊆ T)
    (hl : ∀ p ∈ S, p ∉ rich T M) (xy : W × W) :
    (S.filter (fun p ↦ ends p = xy)).card ≤ M := by
  by_contra! h
  obtain ⟨q,hq⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  apply hl q hq (mem_filter.mpr ⟨hsub hq,?_⟩)
  rw [he]
  exact h.le.trans (card_le_card (filter_subset_filter _ hsub))

/-- Multiplicative cost of taking the union over positions and counting
extensions at scale `K*d`, after the powers of `d` cancel. -/
abbrev lossFactor (k j K : ℕ) := (k+1)*K^(k-j)

/-- If the distinct heavy segments at each position are sparse, deleting all
of their full extensions costs at most half the current family. -/
theorem thin {K d M : ℕ} (hK : 0 < K) (hB : 0 < B) (hj : j ≤ k)
    {G : SimpleGraph W} [DecidableRel G.Adj] (hmax : ∀ v, G.degree v ≤ K*d)
    (A : Finset (Word W k)) (hok : ∀ p ∈ A, p.ok G)
    (hsize : Fintype.card W * d^k ≤ B*A.card)
    (small : ∀ i (hi : i+j ≤ k),
      (2*B*lossFactor k j K) * (rich (A.image (fun p ↦ seg p i j hi)) M).card ≤ Fintype.card W*d^j) :
    ∃ A' ⊆ A, Fintype.card W * d^k ≤ (2*B)*A'.card ∧ BoundedSeg A' j M := by
  classical
  let Pos := Fin (k-j+1)
  have hpos (u : Pos) : u.val+j ≤ k := by have := u.isLt; omega
  let cut (u : Pos) (p : Word W k) := seg p u.val j (hpos u)
  let R (u : Pos) := rich (A.image (cut u)) M
  let E (u : Pos) := A.filter (fun p ↦ cut u p ∈ R u)
  let gone := (univ : Finset Pos).biUnion E
  let L := 2*B*lossFactor k j K
  have hext (u : Pos) : (E u).card ≤ (R u).card * (K*d)^(k-j) := by
    apply fibers_le (cut u) (fun _ hp ↦ (mem_filter.mp hp).2)
    intro q _
    exact extension_count hmax q k u.val (hpos u) _
      (fun p hp ↦ hok p (mem_filter.mp (mem_filter.mp hp).1).1) (fun _ hp ↦ (mem_filter.mp hp).2)
  have hdprod : d^j * d^(k-j) = d^k := by rw [← pow_add, Nat.add_sub_of_le hj]
  have hpaid (u : Pos) : L * (E u).card ≤ K^(k-j) * (Fintype.card W*d^k) := calc
    _ ≤ L*((R u).card*(K*d)^(k-j)) := Nat.mul_le_mul_left _ (hext u)
    _ = (L*(R u).card)*(K*d)^(k-j) := (Nat.mul_assoc L _ _).symm
    _ ≤ (Fintype.card W*d^j)*(K*d)^(k-j) := Nat.mul_le_mul_right _ (small u.val (hpos u))
    _ = _ := by rw [mul_pow, ← hdprod]; ring
  have hbudget : L*gone.card ≤ lossFactor k j K * (Fintype.card W*d^k) := calc
    _ ≤ L * ∑ u : Pos, (E u).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ u : Pos, L*(E u).card := mul_sum ..
    _ ≤ ∑ _ : Pos, K^(k-j)*(Fintype.card W*d^k) := sum_le_sum fun u _ ↦ hpaid u
    _ = (k-j+1)*(K^(k-j)*(Fintype.card W*d^k)) := by simp [Pos]
    _ ≤ (k+1)*(K^(k-j)*(Fintype.card W*d^k)) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [← mul_assoc]
  have hhalf : 2 * gone.card ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left (c := B) _ hB
    calc B*(2*gone.card) = 2*B*gone.card := by ring
         _ ≤ Fintype.card W*d^k := by
           apply Nat.le_of_mul_le_mul_left (c := lossFactor k j K) _ (by dsimp [lossFactor]; positivity)
           calc lossFactor k j K * (2*B*gone.card) = L*gone.card := by dsimp only [L]; ring
                _ ≤ _ := hbudget
         _ ≤ _ := hsize
  have hsub : gone ⊆ A := by
    intro p hp
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hu).1
  let A' := A \ gone
  have hcard : A'.card + gone.card = A.card := card_sdiff_add_card_eq_card hsub
  refine ⟨A',sdiff_subset,?_,?_⟩
  · calc Fintype.card W*d^k ≤ B*A.card := hsize
         _ ≤ B*(2*A'.card) := Nat.mul_le_mul_left _ (by omega)
         _ = _ := by ring
  · intro i hi xy
    let u : Pos := ⟨i,by omega⟩
    change ((A'.image (cut u)).filter (fun p ↦ ends p = xy)).card ≤ M
    apply light_fiber (T := A.image (cut u)) (image_subset_image (sdiff_subset : A' ⊆ A)) _ xy
    intro q hq hrich
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    apply (mem_sdiff.mp hp).2
    exact mem_biUnion.mpr ⟨u,mem_univ _,mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hrich⟩⟩

end TurEx.Bank
