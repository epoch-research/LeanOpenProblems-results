import Submission.E66Calendar

/-! Actual pair placements on a grid. `Twin` is two native tests, never a curve in the
larger field. `Slice` describes a piece of a *pinned* wide input, not a binary relation. -/
namespace E66Incidence
open E66Layout E66Calendar

/-- Partners in absolute slot indices. Only the indicated half-open intervals matter. -/
structure Matching (a : ℕ) where
  y : ℕ → ℕ
  x : ℕ → ℕ
  yr : ∀ i, i < a → a ≤ y i ∧ y i < 2*a
  xr : ∀ j, a ≤ j → j < 2*a → x j < a
  xy : ∀ i, i < a → x (y i) = i
  yx : ∀ j, a ≤ j → j < 2*a → y (x j) = j

namespace Matching
variable {a : ℕ} (p : Matching a)
theorem injY {i k : ℕ} (hi : i < a) (hk : k < a) (h : p.y i = p.y k) : i = k := by
  rw [← p.xy i hi, h,p.xy k hk]

def uniform (σ : Equiv.Perm (Fin a)) : Matching a where
  y i := if h : i < a then a+(σ ⟨i,h⟩).val else a
  x j := if h : j-a < a then (σ.symm ⟨j-a,h⟩).val else 0
  yr i hi := by simp [hi]; have := (σ ⟨i,hi⟩).isLt; omega
  xr j _ hj := by simp [show j-a < a by omega]
  xy i hi := by simp [hi]
  yx j hl hh := by simp [show j-a < a by omega]; omega

/-- The coarsened permutation of a partial round, also for grow without coarsening. -/
def mixY (d g i : ℕ) := if i < g then 2*d+2*i else if i < d then d+i else 2*d+2*(i-d)+1
def mixX (d j : ℕ) := if j < 2*d then j-d else if j%2 = 0 then (j-2*d)/2 else d+(j-2*d)/2

def mix (d g : ℕ) (hg : g ≤ d) : Matching (d+g) where
  y := mixY d g
  x := mixX d
  yr i hi := by unfold mixY; split_ifs <;> omega
  xr j hl hh := by unfold mixX; split_ifs <;> omega
  xy i hi := by unfold mixX mixY; split_ifs <;> omega
  yx j hl hh := by unfold mixX mixY; split_ifs <;> omega

/-- Refine every slot into two, keeping the side (low/high) in the aligned mate. -/
def twice : Matching (2*a) where
  y i := 2*p.y (i/2) + i%2
  x j := 2*p.x (j/2) + j%2
  yr i hi := by have := p.yr (i/2) (by omega); omega
  xr j hl hh := by have := p.xr (j/2) (by omega) (by omega); omega
  xy i hi := by
    have h := p.xy (i/2) (by omega)
    rw [show (2*p.y (i/2) + i%2)/2 = p.y (i/2) by omega,h]; omega
  yx j hl hh := by
    have h := p.yx (j/2) (by omega) (by omega)
    rw [show (2*p.x (j/2) + j%2)/2 = p.x (j/2) by omega,h]; omega
end Matching

abbrev One (L : Layout) (w i j : ℕ) := atom w i j ∈ L.links

def TwinAt (L : Layout) (h i j : ℕ) := ∀ t < 2, One L h (2*i+t) (2*j+t)
def Twin (L : Layout) (w i j : ℕ) := ∃ h, w = 2*h ∧ TwinAt L h i j

def Placed (L : Layout) (w i j : ℕ) := One L w i j ∨ Twin L w i j

/-- `Slice` is used only with its actual large output *entirely* above `top`. -/
def PinnedSlice (L : Layout) (w top i j : ℕ) :=
  One L (2*w) (i/2) (j/2) ∧ i%2 = j%2 ∧ top ≤ (j/2)*(2*w)

/-- The two matchings on the same physical grid. At an internal unpromoted old y,
either both curves are scalar at `w`, or the two matchings agree and there are two
separate genuine scalar pairs at `w/2`. -/
structure Overlay (L M : Layout) (w : ℕ) where
  a : ℕ
  b : ℕ
  oldHalf : L.half = a*w
  newHalf : M.half = b*w
  nested : a ≤ b
  p : Matching a
  q : Matching b
  old : ∀ i < a, Placed L w i (p.y i)
  new : ∀ k < b, Placed M w k (q.y k) ∨ PinnedSlice M w (2*L.half) k (q.y k)
  internal : ∀ i < a, b ≤ p.y i →
    (One L w i (p.y i) ∧ One M w (q.x (p.y i)) (p.y i)) ∨
    (q.x (p.y i) = i ∧ ∃ h, w = 2*h ∧ TwinAt L h i (p.y i) ∧ TwinAt M h i (p.y i))

/-- A partial or sorted snapshot at its OUTPUT width. The only compounds are in the
unpromoted interval; every new top and every sorted edge is literal. -/
inductive Form (w d : ℕ) (L : Layout) : ℕ → Type where
  | mix (g : ℕ) (bound : g ≤ d) (half : L.half = (d+g)*w)
      (fresh : ∀ i < d+g, i < g ∨ d ≤ i → One L w i (Matching.mixY d g i))
      (tail : (∀ i, g ≤ i → i < d → One L w i (d+i)) ∨
        ∃ h, w = 2*h ∧ ∀ i, g ≤ i → i < d → TwinAt L h i (d+i)) : Form w d L (d+g)
  | sort (σ : Equiv.Perm (Fin (2*d))) (eqn : L = uniform w (2*d) σ) : Form w d L (2*d)

namespace Form
variable {w d a : ℕ} {L : Layout}
def mat : Form w d L a → Matching a
  | .mix g hg .. => .mix d g hg
  | .sort σ _ => .uniform σ

theorem half (F : Form w d L a) : L.half = a*w := by
  cases F with
  | mix _ _ h _ _ => exact h
  | sort σ h => rw [h]; rfl

theorem bounds (F : Form w d L a) : d ≤ a ∧ a ≤ 2*d := by cases F <;> omega

theorem uniform_one {w a i : ℕ} (σ : Equiv.Perm (Fin a)) (hi : i < a) :
    One (uniform w a σ) w i ((Matching.uniform σ).y i) := by
  exact mem_uniform_links.mpr ⟨⟨i,hi⟩,by simp [Matching.uniform,hi]⟩

/-- For a compound tail remember its exact original partners. -/
theorem placement (F : Form w d L a) {i : ℕ} (hi : i < a) :
    One L w i (F.mat.y i) ∨ (Twin L w i (F.mat.y i) ∧ i < d ∧ F.mat.y i = d+i) := by
  cases F with
  | sort σ h => subst L; exact .inl (uniform_one _ hi)
  | mix g hg _ fresh tail =>
    by_cases H : i < g ∨ d ≤ i
    · exact .inl (fresh i hi H)
    · have lo : g ≤ i := by omega
      have lt : i < d := by omega
      have he : Matching.mixY d g i = d+i := by simp [Matching.mixY,not_lt.mpr lo,lt]
      change One L w i (Matching.mixY d g i) ∨ _
      rcases tail with h | ⟨h,e,H⟩
      · exact .inl (he ▸ h i lo lt)
      · change _ ∨ Twin L w i (Matching.mixY d g i) ∧ i < d ∧ Matching.mixY d g i = d+i
        exact .inr ⟨⟨h,e,he ▸ H i lo lt⟩,lt,he⟩

theorem placed (F : Form w d L a) {i : ℕ} (hi : i < a) : Placed L w i (F.mat.y i) :=
  (F.placement hi).imp_right And.left

def ofGrow {w d g : ℕ} (hg : g ≤ d) : Form w d (grow w d g) (d+g) :=
  .mix g hg rfl (by
    intro i hi hp; apply mem_grow_links.mpr
    rcases hp with h | h
    · exact .inl ⟨i,h,by simp [Matching.mixY,h]⟩
    · exact .inr (.inl ⟨i-d,by omega,by simp [Matching.mixY,show ¬i<g by omega,
          not_lt.mpr h, Nat.add_sub_of_le h]⟩))
    (.inl fun i h1 h2 => mem_grow_links.mpr (.inr (.inr ⟨i,h1,h2,rfl⟩)))

def ofMerge {w d g : ℕ} (hg : g ≤ d) : Form (2*w) d (merge w d g) (d+g) :=
  .mix g hg (by change (2*d+2*g)*w=(d+g)*(2*w); ring) (by
    intro i hi hp; apply mem_merge_links.mpr
    rcases hp with h | h
    · exact .inl ⟨i,h,by simp [Matching.mixY,h]⟩
    · exact .inr (.inl ⟨i-d,by omega,by simp [Matching.mixY,show ¬i<g by omega,
          not_lt.mpr h, Nat.add_sub_of_le h]⟩))
    (.inr ⟨w,rfl,by
      intro i h1 h2 t ht; apply mem_merge_links.mpr
      exact .inr (.inr ⟨2*i+t,by omega,by omega,by congr 1; omega⟩)⟩)

end Form

/-- Match on the INPUT grid of the next round. Every nonliteral subedge is pinned at
its wide output; no degree estimate for a slice of a free wide relation is required. -/
structure Incoming (M : Layout) (w base : ℕ) where
  b : ℕ
  atLeast : base ≤ b
  half : M.half = b*w
  q : Matching b
  placed : ∀ i < b, One M w i (q.y i) ∨ PinnedSlice M w (2*(base*w)) i (q.y i)

namespace Incoming

def same (M : Layout) (w base b : ℕ) (hb : base ≤ b) (hh : M.half = b*w) (p : Matching b)
    (hp : ∀ i < b, One M w i (p.y i)) : Incoming M w base :=
  ⟨b,hb,hh,p,fun i hi => .inl (hp i hi)⟩

def uniform (w b : ℕ) (σ : Equiv.Perm (Fin b)) : Incoming (E66Layout.uniform w b σ) w b :=
  same _ _ _ _ le_rfl rfl (.uniform σ) (fun _ hi => Form.uniform_one σ hi)

/-- Refinement of a full arbitrary permutation of wide slots. -/
def wideSort (w b : ℕ) (σ : Equiv.Perm (Fin b)) : Incoming (E66Layout.uniform (2*w) b σ) w b :=
  ⟨2*b,by omega,by change b*(2*w)=(2*b)*w; ring,(Matching.uniform σ).twice,by
    intro i hi; right
    let p := Matching.uniform σ
    have li : i/2 < b := by omega
    have yr := p.yr (i/2) li
    have div : (p.twice.y i)/2 = p.y (i/2) := by change (2*_+i%2)/2=_; omega
    refine ⟨div ▸ Form.uniform_one _ li,?_,?_⟩
    · change i%2=(2*_+i%2)%2; omega
    · change 2*(b*w) ≤ p.twice.y i / 2 * (2*w); rw [div]
      calc _ = b*(2*w) := by ring
           _ ≤ _ := Nat.mul_le_mul_right _ yr.1⟩

def grow {w d g : ℕ} (hg : g ≤ d) : Incoming (E66Layout.grow w d g) w d :=
  same _ _ _ _ (by omega : d ≤ d+g) rfl (.mix d g hg) (by
    intro i hi
    let F := Form.ofGrow (w := w) hg
    rcases lt_or_ge i g with h | h
    · exact mem_grow_links.mpr (.inl ⟨i,h,by simp [Matching.mix,Matching.mixY,h]⟩)
    by_cases lt : i < d
    · exact mem_grow_links.mpr (.inr (.inr ⟨i,h,lt,by simp [Matching.mix,Matching.mixY,not_lt.mpr h,lt]⟩))
    · exact mem_grow_links.mpr (.inr (.inl ⟨i-d,by omega,by
        simp [Matching.mix,Matching.mixY,not_lt.mpr h,lt,Nat.add_sub_of_le (by omega : d ≤ i)]⟩)))

def merge {w d g : ℕ} (hg : g ≤ d) : Incoming (E66Layout.merge w d g) w (2*d) :=
  ⟨2*(d+g),by omega,by change (2*d+2*g)*w=2*(d+g)*w; ring,(Matching.mix d g hg).twice,by
    intro k hk
    let i := k/2
    let j := Matching.mixY d g i
    have hi : i < d+g := by dsimp [i]; omega
    change One _ w k (2*j+k%2) ∨ PinnedSlice _ w _ k (2*j+k%2)
    by_cases tail : g ≤ i ∧ i < d
    · left; apply mem_merge_links.mpr; right; right
      have he : j=d+i := by simp [j,Matching.mixY,not_lt.mpr tail.1,tail.2]
      refine ⟨k,?_,?_,?_⟩ <;> dsimp [i] at * <;> (first | omega | (congr 1; omega))
    · right
      have H : One (E66Layout.merge w d g) (2*w) i j := by
        apply mem_merge_links.mpr
        by_cases lo : i < g
        · exact .inl ⟨i,lo,by simp [j,Matching.mixY,lo]⟩
        · have le : d ≤ i := by omega
          exact .inr (.inl ⟨i-d,by omega,by simp [j,Matching.mixY,lo,not_lt.mpr le,Nat.add_sub_of_le le]⟩)
      have hj : 2*d ≤ j := by dsimp [j,Matching.mixY]; split_ifs <;> omega
      have div : (2*j+k%2)/2=j := by omega
      refine ⟨?_,by omega,?_⟩
      · rw [div]; exact H
      · rw [div]; calc 2*(2*d*w) = 2*d*(2*w) := by ring
                     _ ≤ _ := Nat.mul_le_mul_right _ hj⟩
end Incoming

/-- Across the seam all old tail pairs end *below the initial new half*. -/
def adjacent {w d a : ℕ} {L M : Layout} (hw : 0 < w) (F : Form w d L a) (H : Incoming M w (2*d)) : Overlay L M w where
  a := a
  b := H.b
  oldHalf := F.half
  newHalf := H.half
  nested := F.bounds.2.trans H.atLeast
  p := F.mat
  q := H.q
  old _ hi := F.placed hi
  new i hi := (H.placed i hi).imp Or.inl fun ⟨hm,hp,ht⟩ => ⟨hm,hp,(Nat.mul_le_mul_left 2
    (F.half.le.trans (Nat.mul_le_mul_right _ F.bounds.2))).trans ht⟩
  internal i hi hlow := by
    have yr := F.mat.yr i hi
    have ha := F.bounds.2.trans H.atLeast
    have hj : F.mat.y i < 2*H.b := by omega
    have hx := H.q.xr _ hlow hj
    have inv := H.q.yx _ hlow hj
    left; constructor
    · rcases F.placement hi with h | ⟨_,h1,h2⟩
      · exact h
      · have := H.atLeast; omega
    · rcases H.placed _ hx with h | ⟨_,_,ht⟩
      · rwa [inv] at h
      · rw [inv] at ht
        -- A partial wide link above the new initial top cannot enter the old word.
        have less : F.mat.y i / 2 < 2*d := by have := F.bounds.2; omega
        have := Nat.mul_lt_mul_of_pos_right less (by omega : 0 < 2*w)
        rw [show 2*d*(2*w)=2*(2*d*w) by ring] at this
        omega

end E66Incidence
