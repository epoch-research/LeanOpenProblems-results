import Submission.Chain.GeometryTree
import Submission.Chain.TreeCount

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Canonical path windows, their restriction counts, and elementary relative-host facts. -/
namespace SC.Long
open Finset Filter TreeCount
open scoped Classical
noncomputable section

def bit (a : ℕ) : Bool := decide (a%2=1)
def phase (a : ℕ) (o : Bool) := xor (bit a) o
@[simp] theorem phase_zero (o) : phase 0 o = o := by simp [phase,bit]
theorem phase_add (a b : ℕ) (o) : phase b (phase a o) = phase (a+b) o := by
  simp only [phase,bit,parity_add_xor,Bool.xor_assoc]; cases decide (a%2=1) <;> simp

abbrev paths (H : Host) (j : ℕ) (o : Bool) := rows (pathForm j) H o

def window (a t : ℕ) (f : Lab) : Lab := fun x ↦ if x≤t then f (a+x) else 0
@[simp] theorem window_at {a t x} (f : Lab) (hx : x≤t) : window a t f x = f (a+x) := if_pos hx

theorem window_window {a t b u} (hu : b+u≤t) (f : Lab) :
    window b u (window a t f) = window (a+b) u f := by
  funext i; by_cases hi : i≤u <;> simp [window,hi,show i≤u → b+i≤t by omega,Nat.add_assoc]

theorem canonical_row {P : Form} {H o f} (fit : P.Fits H o f) (off : ∀ x, x∉P.verts → f x=0) :
    f ∈ rows P H o := by
  apply mem_filter.mpr; refine ⟨?_,fit⟩
  let g (x : P.verts) : H.verts := ⟨f x,(fit.2.1 x x.property).1⟩
  apply mem_image.mpr; refine ⟨g,mem_univ _,?_⟩
  funext x; by_cases hx : x∈P.verts <;> simp [hx,g,off]

theorem window_row {H a t j o f} (hf : (pathForm j).Fits H o f) (ht : a+t≤j) :
    window a t f ∈ paths H t (phase a o) := by
  refine canonical_row ⟨?_,?_,?_⟩ (by intro x hx; simp_all [window])
  · intro x hx y hy eq
    have hx := mem_path_verts.mp hx; have hy := mem_path_verts.mp hy
    simp only [window_at _ hx,window_at _ hy] at eq
    exact Nat.add_left_cancel (hf.1 (mem_path_verts.mpr (by omega)) (mem_path_verts.mpr (by omega)) eq)
  · intro x hx; have hx := mem_path_verts.mp hx
    obtain ⟨hm,hs⟩ := hf.2.1 (a+x) (mem_path_verts.mpr (by omega))
    rw [window_at _ hx]; exact ⟨hm,hs.trans (phase_add ..).symm⟩
  · rintro ⟨x,y⟩ he; obtain ⟨hx,rfl⟩ := mem_path_edges.mp he
    simpa only [window_at _ (show x≤t by omega),window_at _ (show x+1≤t by omega),Nat.add_assoc] using
      hf.2.2 (a+x,a+x+1) (mem_path_edges.mpr ⟨by omega,rfl⟩)

@[simp] theorem window_full {H j o f} (hf : f ∈ paths H j o) : window 0 j f = f := by
  funext i; by_cases hi : i≤j <;> simp [window,hi,row_off hf (x:=i),mem_path_verts]

def ends (j : ℕ) (f : Lab) := (f 0,f j)

def fiber {α β : Type*} [DecidableEq β] (S : Finset α) (k : α → β) (z : β) := S.filter (k · = z)

theorem ext_count {H j o D} (hD : ∀ x, (H.nb x).card ≤ D) {S : Finset Lab}
    (hS : S ⊆ paths H j o) {A : Finset ℕ} (hA : ∀ i ∈ A, i≤j) (hn : A.Nonempty) {v : Lab}
    (ha : ∀ f∈S, ∀ i∈A, f i = v i) : S.card ≤ D^(j+1-A.card) := by
  have sub : S ⊆ pinned (pathForm j) H o A v := fun f hf ↦ mem_filter.mpr ⟨hS hf,ha f hf⟩
  have h := tree_ext_bound (o:=o) (path_tree j) (fun i hi ↦ mem_path_verts.mpr (hA i hi)) hn hD v
  exact (card_le_card sub).trans (by simpa only [pinned,pathForm,card_range] using h)

theorem window_count {H j o D a t} (ht : a+t≤j) (hD : ∀ x, (H.nb x).card ≤ D)
    {S : Finset Lab} (hS : S ⊆ paths H j o) (v : Lab) :
    (fiber S (window a t) v).card ≤ D^(j-t) := by
  let A := (range (t+1)).image (a+·)
  have hc : A.card = t+1 := by simp [A,card_image_of_injective _ (show Function.Injective (a+·) from fun _ _ ↦ Nat.add_left_cancel)]
  have hb := ext_count (S:=fiber S (window a t) v) hD ((filter_subset ..).trans hS) (A:=A)
    (by intro i hi; obtain ⟨x,hx,rfl⟩ := mem_image.mp hi; simp at hx; omega)
    ⟨a+0, mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩ (v:=fun i ↦ v (i-a)) (by
      intro f hf i hi; obtain ⟨x,hx,rfl⟩ := mem_image.mp hi; simp at hx
      have e := congrFun (mem_filter.mp hf).2 x
      simpa [window,show x≤t by omega] using e)
  simpa only [hc, Nat.add_sub_add_right] using hb

theorem two_count {H j o D a b x y} (ha : a≤j) (hb : b≤j) (hne : a≠b)
    (hD : ∀ z, (H.nb z).card ≤ D) {S : Finset Lab} (hS : S ⊆ paths H j o)
    (hv : ∀ f∈S, f a=x ∧ f b=y) : S.card ≤ D^(j-1) := by
  have h := ext_count hD hS (A:={a,b}) (by simp [ha,hb]) (insert_nonempty ..)
    (v:=fun i ↦ if i=a then x else y) (by
      intro f hf i hi; rcases mem_insert.mp hi with rfl|hi
      · simpa using (hv _ hf).1
      · obtain rfl := mem_singleton.mp hi; simpa [Ne.symm hne] using (hv _ hf).2)
  simpa [hne,show j+1-2=j-1 by omega] using h

theorem path_cap {H j o D} (hD : ∀ x, (H.nb x).card≤D) :
    (paths H j o).card ≤ H.verts.card * D^j := by simpa using tree_row_bound (o:=o) (path_tree j) hD

theorem adj_sub {H G : Host} (sub : H.Sub G) {x y} : H.Adj x y → G.Adj x y := Or.imp (@sub.2.2 _) (@sub.2.2 _)
theorem fits_sub {H G : Host} (sub : H.Sub G) {P : Form} {o f} (hf : P.Fits H o f) : P.Fits G o f :=
  ⟨hf.1,fun x hx ↦ by simpa only [← sub.1,← sub.2.1] using hf.2.1 x hx,
   fun e he ↦ adj_sub sub (hf.2.2 e he)⟩
theorem bounded_sub {W : World} {G H : Seq} (hb : W.Bounded G) (hr : W.Ref H G) : W.Bounded H := by
  filter_upwards [hb,hr.2] with i hb hs
  refine ⟨hs.1 ▸ hb.1, fun x ↦ (card_le_card ?_).trans (hb.2 x)⟩
  exact fun y hy ↦ mem_filter.mpr ⟨hs.1 ▸ (mem_filter.mp hy).1,adj_sub hs (mem_filter.mp hy).2⟩
theorem ref_trans {W : World} {G H J : Seq} (hj : W.Ref J H) (hh : W.Ref H G) : W.Ref J G := by
  refine ⟨hj.1,?_⟩; filter_upwards [hj.2,hh.2] with i a b
  exact ⟨a.1.trans b.1,a.2.1.trans b.2.1,a.2.2.trans b.2.2⟩
theorem ref_self {W : World} {G : Seq} (hd : W.Dense G) : W.Ref G G :=
  ⟨hd,Eventually.of_forall fun _ ↦ ⟨rfl,rfl,Subset.rfl⟩⟩
theorem negl_sub {W : World} {G H : Seq} (hr : W.Ref H G) {P o} (hn : W.Negl G P o) : W.Negl H P o := by
  intro C; obtain ⟨M,hm⟩ := hn C; refine ⟨M,?_⟩
  filter_upwards [hm,hr.2] with i hm hs
  refine lt_of_le_of_lt (Nat.mul_le_mul_left C (card_le_card ?_)) hm
  intro f hf; obtain ⟨hf,F,hF,he⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨canonical_row (fits_sub hs (row_fits hf)) (fun _ ↦ row_off hf),F,
    ⟨fun r ↦ fits_sub hs (hF.1 r),hF.2⟩,he⟩

end
end SC.Long
