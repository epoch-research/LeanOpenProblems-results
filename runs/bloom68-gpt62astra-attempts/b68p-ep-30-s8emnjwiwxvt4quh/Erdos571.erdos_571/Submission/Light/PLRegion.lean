import Submission.Light.PLGrowth

/-! # Connected region counting at an arbitrary fixed position -/
namespace PP.PL
open Finset
noncomputable section
open Classical
local instance regionFunDecEq {α β : Type} : DecidableEq (α → β) := fun _ _ => propDecidable _
variable {P V M : Type} [Fintype V] {G : SimpleGraph V} {Δ : ℕ} {A : Finset P} {R : P→P→Prop}

theorem pin_upper (deg : ∀ v, G.degree v≤Δ) (conn : Linked A R) (S : Finset M) (val : M→P→V)
    (edge : ∀ m∈S, ∀ x∈A, ∀ y∈A, R x y → G.Adj (val m x) (val m y))
    (sep : ∀ r∈S, ∀ s∈S, (∀ x∈A, val r x=val s x) → r=s) {p : P} (hp : p∈A) (v : V) :
    (slice S (fun m => val m p) v).card ≤ Δ^(A.card-1) := by
  have H := extend_upper deg conn (slice S (fun m => val m p) v) val (fun m hm => edge m (mem_slice.mp hm).1)
    (fun m hm r hr => sep m (mem_slice.mp hm).1 r (mem_slice.mp hr).1) {p} (singleton_subset_iff.mpr hp) (singleton_nonempty p) (by
      intro m hm r hr y hy; rw [mem_singleton.mp hy]; exact (mem_slice.mp hm).2.trans (mem_slice.mp hr).2.symm)
  simpa only [card_singleton] using H

def regionRead (q : A→V) (p : A) (x : P) := if hx : x∈A then q ⟨x,hx⟩ else q p

omit [Fintype V] in
lemma region_on (q : A→V) (p : A) {x : P} (hx : x∈A) : regionRead q p x=q ⟨x,hx⟩ := dif_pos hx

theorem region_upper (deg : ∀ v, G.degree v≤Δ) (conn : Linked A R) (p : A) (S : Finset M) (val : M→P→V)
    (edge : ∀ m∈S, ∀ x∈A, ∀ y∈A, R x y → G.Adj (val m x) (val m y)) :
    (S.image (fun m (x : A) => val m x.val)).card ≤ Fintype.card V*Δ^(A.card-1) := by
  let B := S.image (fun m (x : A) => val m x.val)
  let read (m : A→V) := regionRead m p
  have edges (m) (hm : m∈B) (x) (hx : x∈A) (y) (hy : y∈A) (t : R x y) : G.Adj (read m x) (read m y) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm; change G.Adj (regionRead _ p x) (regionRead _ p y); rw [region_on _ _ hx,region_on _ _ hy]; exact edge a ha x hx y hy t
  have sep (m : A→V) (_ : m∈B) (r : A→V) (_ : r∈B) (h : ∀ x∈A, read m x=read r x) : m=r := by
    funext x; simpa only [read,region_on _ _ x.prop] using h x x.prop
  have fiber v := pin_upper deg conn B read edges sep p.prop v
  exact (card_le_fibres B (fun m => read m p) (fun v _ => fiber v)).trans (Nat.mul_le_mul_right _ (card_le_univ _))

/-- `Linked` of a union of two connected parts meeting in at least one
vertex. This is convenient for concatenations and for adding boundary rays. -/
lemma linked_union {A B : Finset P} (a : Linked A R) (b : Linked B R) (common : ∃x∈A,x∈B) : Linked (A∪B) R := by
  intro D hD hne he; by_contra! H
  have flat (S : Finset P) (hs : S⊆A∪B) (conn : Linked S R) (hit : (D∩S).Nonempty) : S⊆D := by
    intro y hy; by_contra hn
    have ne : D∩S≠S := fun h => hn (inter_subset_left (h ▸ hy))
    obtain ⟨x,hx,hno,z,hz,hr⟩ := conn (D∩S) inter_subset_right hit ne
    exact H x (hs hx) (fun h => hno (mem_inter.mpr ⟨h,hx⟩)) z (mem_inter.mp hz).1 hr
  obtain ⟨z,hzA,hzB⟩ := common; obtain ⟨x,hx⟩ := hne
  have both : A⊆D ∧ B⊆D := by
    rcases mem_union.mp (hD hx) with h|h
    · have hA := flat A subset_union_left a ⟨x,mem_inter.mpr ⟨hx,h⟩⟩
      exact ⟨hA,flat B subset_union_right b ⟨z,mem_inter.mpr ⟨hA hzA,hzB⟩⟩⟩
    · have hB := flat B subset_union_right b ⟨x,mem_inter.mpr ⟨hx,h⟩⟩
      exact ⟨flat A subset_union_left a ⟨z,mem_inter.mpr ⟨hB hzB,hzA⟩⟩,hB⟩
  exact he (Subset.antisymm hD (union_subset both.1 both.2))

lemma Linked.mono {A : Finset P} {R' : P→P→Prop} (h : Linked A R) (le : ∀ x y, R x y → R' x y) : Linked A R' := by
  intro D hD hne he; obtain ⟨x,hx,hx',y,hy,hr⟩ := h D hD hne he; exact ⟨x,hx,hx',y,hy,le _ _ hr⟩

/-- Add one position at an old neighbour, in either direction. -/
lemma linked_insert [DecidableEq P] {x y : P} (h : Linked A R) (hy : y∈A) (hxy : R x y) (hyx : R y x) : Linked (insert x A) R := by
  intro D hD ne proper; by_contra! no
  have hit : (D∩A).Nonempty := by
    obtain ⟨p,hp⟩ := ne; rcases mem_insert.mp (hD hp) with rfl|h
    · exact ⟨y,mem_inter.mpr ⟨by by_contra n; exact no _ (mem_insert_of_mem hy) n _ hp hxy,hy⟩⟩
    · exact ⟨p,mem_inter.mpr ⟨hp,h⟩⟩
  have cover : A⊆D := by intro p hp; by_contra hn
                         have neq : D∩A≠A := fun e => hn (inter_subset_left (e ▸ hp))
                         obtain ⟨a,ha,hna,b,hb,hr⟩ := h (D∩A) inter_subset_right hit neq
                         exact no a (mem_insert_of_mem ha) (fun hh => hna (mem_inter.mpr ⟨hh,ha⟩)) b (mem_inter.mp hb).1 hr
  exact proper (Subset.antisymm hD (insert_subset (by by_contra hn; exact no _ (mem_insert_self ..) hn y (cover hy) hyx) cover))

end
end PP.PL
