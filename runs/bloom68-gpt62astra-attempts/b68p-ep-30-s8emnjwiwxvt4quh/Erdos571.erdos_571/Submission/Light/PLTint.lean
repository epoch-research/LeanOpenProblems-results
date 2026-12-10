import Submission.Construction.PBase

/-! # Orientation transport to any labelled position -/
namespace PP.PL
open Finset

def flipN : ℕ → Bool → Bool
  | 0, b => b
  | i+1, b => !(flipN i b)
@[simp] theorem flipN_zero (b : Bool) : flipN 0 b=b := rfl
@[simp] theorem flipN_succ (n : ℕ) (b : Bool) : flipN (n+1) b= !(flipN n b) := rfl

theorem flipN_add (a j : ℕ) (b : Bool) : flipN (a+j) b = flipN j (flipN a b) := by induction j <;> simp_all [flipN]

theorem flipN_inj (n : ℕ) : Function.Injective (flipN n) := by
  intro b b'; induction n with
  | zero => exact id
  | succ n ih => intro h; apply ih; simpa using congrArg Bool.not h

def hubDepth (T : Page) (i : ℕ) := (i-T.lo)*T.k

def depth (T : Page) : Pos → ℕ
  | .hub i => hubDepth T i
  | .direct i => hubDepth T i+1
  | .tip i _ => hubDepth T i+T.k
  | .mid (.arm i _) s | .mid (.spine i) s => hubDepth T i+s

private theorem flip_hom {V : Type} {G : SimpleGraph V} {col : V → Bool} (hc : Proper G col)
    {z w : V} (h : G.Adj z w) : col w= !(col z) := by
  have := hc h; cases e : col z <;> cases e' : col w <;> simp_all

variable {T : Page} {V : Type} {G : SimpleGraph V} {col : V → Bool} {f : Pos → V}

theorem link_side (hc : Proper G col) (hf : ∀ e∈T.edges, G.Adj (f e.1) (f e.2))
    {l : Link} (hl : l∈T.links) {s : ℕ} (hs : s≤T.k) :
    col (f (l.atPos T.k s))=flipN s (col (f l.start)) := by
  induction s with
  | zero => simp [Link.atPos]
  | succ j ih =>
    have he := hf _ (mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_image_of_mem _ (mem_range.mpr (by omega : j<T.k))⟩))
    exact (flip_hom hc he).trans (congrArg Bool.not (ih (by omega)))

theorem hub_side (hk : 0<T.k) (hc : Proper G col) (hf : ∀ e∈T.edges, G.Adj (f e.1) (f e.2))
    {i : ℕ} (h : i ∈ T.hubs) : col (f (.hub i)) = flipN (hubDepth T i) (col (f (.hub T.lo))) := by
  obtain ⟨hli,hih⟩ := mem_Ico.mp h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hli
  induction j with
  | zero => simp [hubDepth]
  | succ j ih =>
    have hlt : T.lo+j ∈ Ico T.lo (T.hi-1) := mem_Ico.mpr ⟨by omega,by omega⟩
    have hlink := link_side hc hf (l := .spine (T.lo+j)) (mem_union_left _ (mem_image_of_mem _ hlt)) (s := T.k) le_rfl
    have hstep : col (f (.hub (T.lo+j+1))) = flipN T.k (col (f (.hub (T.lo+j)))) := by simpa [Link.atPos,Nat.ne_of_gt hk] using hlink
    have hI : col (f (.hub (T.lo+j))) = _ := ih (mem_Ico.mpr ⟨by omega,by omega⟩) (by omega) (by omega)
    rw [show T.lo+(j+1) = T.lo+j+1 by omega,hstep,hI]
    simp [hubDepth, show T.lo+j+1-T.lo=j+1 by omega,Nat.succ_mul,flipN_add]

/-- Every embedding (injectivity not needed) has the colour prescribed by the
first hub and the position's depth. Can be used in reverse for a shifted cut. -/
theorem page_side (hk : 0<T.k) (hc : Proper G col) (hf : ∀ e∈T.edges, G.Adj (f e.1) (f e.2))
    {p : Pos} (h : p∈T.vertices) : col (f p)=flipN (depth T p) (col (f (.hub T.lo))) := by
  rcases mem_union.mp h with h|h
  · rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have h' := flip_hom hc (hf _ (mem_union_left _ (mem_image_of_mem _ hi)))
      exact h'.trans (congrArg Bool.not (hub_side hk hc hf hi))
    · obtain ⟨i,hi,hh⟩ := mem_biUnion.mp h; obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
      have hl : Link.arm i j ∈ T.links := mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hj⟩)
      have h' := link_side hc hf hl (s := T.k) le_rfl
      simpa only [depth,flipN_add,Link.atPos,if_neg (Nat.ne_of_gt hk),if_true,Link.stop,Link.start,hub_side hk hc hf hi] using h'
  · rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h; exact hub_side hk hc hf hi
    · obtain ⟨l,hl,hh⟩ := mem_biUnion.mp h; obtain ⟨s,hs,rfl⟩ := mem_image.mp hh
      obtain ⟨hs₁,hs₂⟩ := mem_Ico.mp hs
      have h' := link_side hc hf hl hs₂.le
      cases l with
      | spine i =>
        have hg : i∈T.hubs := by simp [Page.links,Page.hubs] at hl ⊢; omega
        simpa [Link.atPos,show s≠0 by omega,Nat.ne_of_lt hs₂,depth,flipN_add,hub_side hk hc hf hg] using h'
      | arm i j =>
        have hg : i∈T.hubs := by simp [Page.links] at hl; exact hl.1
        simpa [Link.atPos,show s≠0 by omega,Nat.ne_of_lt hs₂,depth,flipN_add,hub_side hk hc hf hg] using h'

theorem orient_at_pin (hk : 0<T.k) (hc : Proper G col) (hf : ∀ e∈T.edges, G.Adj (f e.1) (f e.2))
    {p : Pos} (h : p∈T.vertices) {b : Bool} (hcol : col (f p)=flipN (depth T p) b) :
    col (f (.hub T.lo))=b := flipN_inj _ ((page_side hk hc hf h).symm.trans hcol)

end PP.PL
