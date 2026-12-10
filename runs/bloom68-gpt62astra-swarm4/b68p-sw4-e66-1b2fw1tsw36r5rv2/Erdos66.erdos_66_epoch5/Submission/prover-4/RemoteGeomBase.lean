import Submission.NearGeomBase

/-! Low-to-high counting on arbitrary finite subpools of actual ordered sums. -/
noncomputable section
namespace Erdos66.Geom.Remote
open Finset Layout
abbrev Pair := ℕ × ℕ
abbrev span (u : ℕ → ℕ) (l h : ℕ) := ∏ f ∈ Ico l h, u f
abbrev modL (A : Layout) (f : ℕ) (z : Pair) := z.1 % P A.M f
abbrev quoL (A : Layout) (f : ℕ) (z : Pair) := z.1 / P A.M f
abbrev Zidx (A : Layout) (s t : ℕ) := max (A.hi s) (A.lo t)

structure Windows (A : Layout) (s t : ℕ) : Prop where
  ws : A.lo s ≤ A.hi s
  wt : A.lo t ≤ A.hi t
  lo : A.lo s ≤ A.lo t
  hi : A.hi s ≤ A.hi t

def dyad (A : Layout) (s t n S : ℕ) : Finset Pair :=
  (A.edges s t n).filter fun z => S ≤ z.1 ∧ z.1 < 2*S

@[simp] lemma mem_dyad {A : Layout} {s t n S : ℕ} {z : Pair} : z ∈ dyad A s t n S ↔
    z ∈ A.edges s t n ∧ S ≤ z.1 ∧ z.1 < 2*S := mem_filter

/-- The possible next *first* digits above any reached lower residue. -/
def Branch (A : Layout) (X : Finset Pair) (f B : ℕ) := ∀ z ∈ X,
  ∃ T : Finset ℕ, T.card ≤ B ∧ ∀ w ∈ X, modL A f w = modL A f z → digit A.M f w.1 ∈ T

lemma prefix_step {A : Layout} {X : Finset Pair} {f B : ℕ} (hb : Branch A X f B) :
    (X.image (modL A (f+1))).card ≤ (X.image (modL A f)).card * B := by
  classical
  let S := X.image (modL A f)
  let D (r : ℕ) := (X.filter (fun w => modL A f w = r)).image (fun w => digit A.M f w.1)
  let N (r : ℕ) := (D r).image (fun d => r + P A.M f*d)
  have hN (r) (hr : r ∈ S) : (N r).card ≤ B := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    obtain ⟨T,hT,hm⟩ := hb z hz
    apply card_image_le.trans ((card_le_card ?_).trans hT)
    intro x hx; obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact hm _ (mem_filter.mp hw).1 (mem_filter.mp hw).2
  have hs : X.image (modL A (f+1)) ⊆ S.biUnion N := by
    intro x hx; obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hw,mem_image.mpr ⟨_,
      mem_image_of_mem _ (mem_filter.mpr ⟨hw,rfl⟩),(mod_P_succ _ _ _).symm⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans (by simpa [nsmul_eq_mul] using S.sum_le_card_nsmul _ _ hN))

lemma prefix_bound {A : Layout} {X : Finset Pair} {L H C : ℕ} (h : L ≤ H) (u : ℕ → ℕ)
    (hc : (X.image (modL A L)).card ≤ C)
    (hb : ∀ f, L ≤ f → f < H → Branch A X f (u f)) :
    (X.image (modL A H)).card ≤ C * span u L H := by
  induction H, h using Nat.le_induction with
  | base => simpa [span] using hc
  | succ f hf ih =>
    rw [span, prod_Ico_succ_top hf, ← Nat.mul_assoc]
    exact (prefix_step (hb f hf (Nat.lt_succ_self _))).trans
      (Nat.mul_le_mul_right _ (ih (fun g hg hgf => hb g hg (by omega))))

variable {A : Layout} {s t n f : ℕ} {X : Finset Pair}

def Sums (X : Finset Pair) (n : ℕ) := ∀ z ∈ X, z.1+z.2=n

lemma edges_sums (he : X ⊆ A.edges s t n) : Sums X n := fun _ hz => (A.mem_edges.mp (he hz)).1

lemma pref_of_left (h : Sums X n) {z w : Pair} (hz : z ∈ X) (hw : w ∈ X)
    (e : modL A f w = modL A f z) : pref A.M f w = pref A.M f z :=
  Prod.ext e (Nat.ModEq.add_left_cancel e (by rw [h w hw,h z hz]))

lemma fst_inj (h : Sums X n) : Set.InjOn (Prod.fst : Pair → ℕ) (X : Set Pair) := by
  intro z hz w hw e
  have := h z hz; have := h w hw; exact Prod.ext e (by omega)

lemma snd_inj (h : Sums X n) : Set.InjOn (Prod.snd : Pair → ℕ) (X : Set Pair) := by
  intro z hz w hw e
  have := h z hz; have := h w hw; exact Prod.ext (by omega) e

lemma finish (h : Sums X n) (A : Layout) (f : ℕ) :
    X.card ≤ (X.image (modL A f)).card * (X.image (quoL A f)).card := by
  rw [←card_product]
  apply card_le_card_of_injOn (fun z => (modL A f z,quoL A f z))
  · intro z hz; exact mem_product.mpr ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
  intro z hz w hw e
  exact fst_inj h hz hw ((Nat.ext_div_mod_iff _ _ _).mpr ⟨congrArg Prod.snd e,congrArg Prod.fst e⟩)

lemma univ_bottom (A : Layout) (X : Finset Pair) (f : ℕ) : (X.image (modL A f)).card ≤ P A.M f := by
  apply (card_le_card (t:=range (P A.M f)) ?_).trans_eq (card_range _)
  intro x hx; obtain ⟨z,_,rfl⟩ := mem_image.mp hx; exact mem_range.mpr (Nat.mod_lt _ (P_pos A.hM _))

lemma single_image {α β : Type*} [DecidableEq β] {Y : Finset α} {g : α → β}
    (hs : ∀ z ∈ Y, ∀ w ∈ Y, g z = g w) : (Y.image g).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy; obtain ⟨z,hz,rfl⟩ := mem_image.mp hx; obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  exact hs z hz w hw

lemma key_mod {a b u : ℕ} (hu : A.lo u ≤ A.hi u) (e : A.keyAt u a = A.keyAt u b) :
    a % P A.M (A.lo u) = b % P A.M (A.lo u) :=
  Nat.ModEq.of_dvd (P_dvd (le_min hu (by omega))) (congrArg Key.bottom e)

lemma key_quo {a b u : ℕ} (hu : A.lo u ≤ A.hi u) (e : A.keyAt u a = A.keyAt u b) :
    a / P A.M (A.hi u) = b / P A.M (A.hi u) :=
  div_eq_of_dvd (P_dvd (max_le hu (Nat.sub_le ..))) (congrArg Key.top e)

lemma left_bottom (h : Windows A s t) (v : Key) (hv : ∀ z ∈ X, A.keyAt s z.1=v) :
    (X.image (modL A (A.lo s))).card ≤ 1 :=
  single_image fun z hz w hw => key_mod h.ws ((hv z hz).trans (hv w hw).symm)

lemma right_bottom (ht : A.lo t ≤ A.hi t) (hn : Sums X n) (v : Key) (hv : ∀ z ∈ X, A.keyAt t z.2=v) :
    (X.image (modL A (A.lo t))).card ≤ 1 :=
  single_image fun z hz w hw => Nat.ModEq.add_right_cancel (key_mod ht ((hv z hz).trans (hv w hw).symm))
    (by rw [hn z hz,hn w hw])

lemma left_top (hs : A.lo s ≤ A.hi s) (hf : A.hi s ≤ f) (v : Key) (hv : ∀ z ∈ X, A.keyAt s z.1=v) :
    (X.image (quoL A f)).card ≤ 1 :=
  single_image fun z hz w hw => div_eq_of_dvd (P_dvd hf) (key_quo hs ((hv z hz).trans (hv w hw).symm))

end Erdos66.Geom.Remote
