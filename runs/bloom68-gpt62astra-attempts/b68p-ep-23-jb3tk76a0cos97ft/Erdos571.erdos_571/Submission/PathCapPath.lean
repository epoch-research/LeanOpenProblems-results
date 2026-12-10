import Submission.Host

/-! # Ordered path coordinates for the longer path cap

`Path H j` is literally a copy of the standard path graph. Natural coordinates
are clamped only to make expressions for subpaths independent of proof terms;
all injectivity, adjacency and restriction lemmas below use in-range indices.
-/
namespace E571.PathCap
open Finset SimpleGraph

abbrev Path {n : ℕ} (H : Host n) (j : ℕ) := (pathGraph (j+1)).Copy H.G

namespace Path
variable {n j m : ℕ} {H : Host n}

def pt (p : Path H j) (i : ℕ) : Fin n := p ⟨min i j, by omega⟩

lemma pt_fin (p : Path H j) (i : Fin (j+1)) : p.pt i.val = p i := by
  unfold pt; congr 1; apply Fin.ext; exact min_eq_left (by omega)

lemma pt_inj (p : Path H j) {i k : ℕ} (hi : i ≤ j) (hk : k ≤ j) (e : p.pt i = p.pt k) : i = k := by
  have := congrArg Fin.val (p.injective e)
  simpa only [min_eq_left hi,min_eq_left hk] using this

lemma ext_pt {p q : Path H j} (he : ∀ i ≤ j, p.pt i = q.pt i) : p = q := by
  apply Copy.ext; intro i; simpa only [pt_fin] using he i.val (by omega)

lemma next (p : Path H j) (i : ℕ) (hi : i < j) : H.G.Adj (p.pt i) (p.pt (i+1)) := by
  apply p.toHom.map_adj; apply pathGraph_adj.mpr; left
  change min i j + 1 = min (i+1) j; omega

def ends (p : Path H j) : Fin n × Fin n := (p.pt 0,p.pt j)

/-- Package in-range coordinate data as an actual injective graph homomorphism. -/
def ofCoords (f : ℕ → Fin n) (inj : ∀ i ≤ j, ∀ k ≤ j, f i = f k → i = k)
    (edge : ∀ i < j, H.G.Adj (f i) (f (i+1))) : Path H j where
  toHom := ⟨fun i => f i.val,by
    intro u v ha; rcases pathGraph_adj.mp ha with e|e
    · simpa only [← e] using edge u.val (by omega)
    · simpa only [← e] using (edge v.val (by omega)).symm⟩
  injective' := fun i k e => Fin.ext (inj _ (by omega) _ (by omega) e)

lemma pt_ofCoords (f : ℕ → Fin n) (inj edge) {i : ℕ} (hi : i ≤ j) :
    (ofCoords (H := H) (j := j) f inj edge).pt i = f i := by
  change f (min i j) = f i; rw [min_eq_left hi]

/-- Window of `m` edges starting at `a`. In particular `m=0` is a vertex. -/
def window (a m : ℕ) (h : a+m ≤ j) (p : Path H j) : Path H m :=
  ofCoords (fun i => p.pt (a+i)) (fun i hi k hk e => Nat.add_left_cancel (p.pt_inj (by omega) (by omega) e))
    (fun i hi => p.next (a+i) (by omega))

lemma window_pt (p : Path H j) {a m : ℕ} (h : a+m ≤ j) {i : ℕ} (hi : i ≤ m) :
    (window a m h p).pt i = p.pt (a+i) := pt_ofCoords _ _ _ hi

lemma window_eq_iff {p q : Path H j} {a m : ℕ} (h : a+m ≤ j) :
    window a m h p = window a m h q ↔ ∀ i, a ≤ i → i ≤ a+m → p.pt i = q.pt i := by
  constructor
  · intro he i ha hb
    have e := congrArg (fun r : Path H m => r.pt (i-a)) he
    simpa only [window_pt _ h (show i-a ≤ m by omega),show a+(i-a) = i by omega] using e
  · intro he; apply ext_pt; intro i hi; rw [window_pt _ h hi,window_pt _ h hi]; apply he <;> omega

/-- Reverse the observation, not the host's named sides. -/
def reverse (p : Path H j) : Path H j := ofCoords (fun i => p.pt (j-i)) (by
  intro i hi k hk e; have := p.pt_inj (Nat.sub_le ..) (Nat.sub_le ..) e; omega) (by
  intro i hi; simpa only [show j-(i+1)+1 = j-i by omega] using (p.next (j-(i+1)) (by omega)).symm)

lemma reverse_pt (p : Path H j) {i : ℕ} (hi : i ≤ j) : p.reverse.pt i = p.pt (j-i) := pt_ofCoords _ _ _ hi

@[simp] lemma reverse_reverse (p : Path H j) : p.reverse.reverse = p := by
  apply ext_pt; intro i hi; simp only [reverse_pt _ hi,reverse_pt _ (Nat.sub_le ..),show j-(j-i)=i by omega]

lemma reverse_injective : Function.Injective (reverse (H := H) (j := j)) := Function.LeftInverse.injective reverse_reverse

end Path
end E571.PathCap
