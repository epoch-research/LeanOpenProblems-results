import Submission.HN.HNDraft.Grid
import Submission.HN.HNDraft.HeavyWidth

/-! Radon graph contact-cycle interface: near a point of a fixed compact region,
two arbitrarily close local graphs have a cyclic union if locally dominant
hues can be joined by a heavy path. -/

namespace HNMesh
open HNGrid HNWidth Set Metric MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

def Q : Set ℂ := closedBall 0 12

def side : Fin 3 → Set ℂ
  | 0 => {z | z.re + z.im = 12}
  | 1 => {z ∈ Q | z.re = 0}
  | 2 => {z ∈ Q | z.im = 0}

def spacing (n : ℕ) : ℝ := 12 / n

def site (n x y : ℕ) : ℂ := ⟨x * spacing n, y * spacing n⟩

theorem spacing_nonneg (n : ℕ) : 0 ≤ spacing n := by unfold spacing; positivity

theorem site_mem_Q {n x y : ℕ} (hn : 0 < n) (hs : x+y ≤ n) : site n x y ∈ Q := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hs' : (x:ℝ) + y ≤ n := by exact_mod_cast hs
  change dist (site n x y) 0 ≤ 12
  rw [dist_zero_right]
  calc ‖site n x y‖ ≤ _ := Complex.norm_le_abs_re_add_abs_im _
       _ ≤ 12 := by
         change |↑x * spacing n| + |↑y * spacing n| ≤ 12
         rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg x) (spacing_nonneg n)),
           abs_of_nonneg (mul_nonneg (Nat.cast_nonneg y) (spacing_nonneg n)), ← add_mul,
           spacing, ← mul_div_assoc, div_le_iff₀ hn']
         linarith

theorem site_left {n y : ℕ} (hn : 0<n) (hy : y ≤ n) : site n 0 y ∈ side 1 :=
  ⟨site_mem_Q hn (by omega), by simp [site]⟩

theorem site_bottom {n x : ℕ} (hn : 0<n) (hx : x ≤ n) : site n x 0 ∈ side 2 :=
  ⟨site_mem_Q hn (by omega), by simp [site]⟩

theorem site_slant {n x y : ℕ} (hn : 0<n) (h : x+y = n) : site n x y ∈ side 0 := by
  change x * spacing n + y * spacing n = 12
  rw [← add_mul, ← Nat.cast_add, h, spacing]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

theorem dist_horizontal (n x y : ℕ) : dist (site n x y) (site n (x+1) y) ≤ 2 * spacing n := by
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp [site, add_mul, abs_of_nonneg (spacing_nonneg n)]
  linarith [spacing_nonneg n]

theorem dist_vertical (n x y : ℕ) : dist (site n x y) (site n x (y+1)) ≤ 2 * spacing n := by
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp [site, add_mul, abs_of_nonneg (spacing_nonneg n)]
  linarith [spacing_nonneg n]

theorem dist_diagonal (n x y : ℕ) : dist (site n (x+1) y) (site n x (y+1)) ≤ 2 * spacing n := by
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp [site, add_mul, abs_of_nonneg (spacing_nonneg n)]
  linarith

/-- A set with width `<2` measured from our compact triangle misses a side. -/
theorem exists_disjoint_side {K : Set ℂ}
    (hk : ∀ x ∈ K, x ∈ Q → ∀ y ∈ K, dist x y < 2) : ∃ s, Disjoint K (side s) := by
  by_contra! h
  obtain ⟨a,ha,h₀⟩ := not_disjoint_iff.mp (h 0)
  obtain ⟨b,hb,h₁⟩ := not_disjoint_iff.mp (h 1)
  obtain ⟨c,hc,h₂⟩ := not_disjoint_iff.mp (h 2)
  change a.re + a.im = 12 at h₀
  change b ∈ Q ∧ b.re = 0 at h₁
  change c ∈ Q ∧ c.im = 0 at h₂
  have hab : (a-b).re < 2 := (Complex.re_le_norm _).trans_lt (by rw [← dist_eq_norm, _root_.dist_comm]; exact hk b hb h₁.1 a ha)
  have hac : (a-c).im < 2 := (Complex.im_le_norm _).trans_lt (by rw [← dist_eq_norm, _root_.dist_comm]; exact hk c hc h₂.1 a ha)
  simp only [Complex.sub_re, Complex.sub_im, h₁.2, h₂.2, sub_zero] at hab hac
  linarith

/-- Basic manipulation of `HNGrid.Chain`. -/
theorem map_chain {α β : Type*} {R₁ : α → α → Prop} {R₂ : β → β → Prop} (f : α → β)
    (h : ∀ x y, R₁ x y → R₂ (f x) (f y)) {a b : α} {l : List α} (hl : Chain R₁ a l b) :
    Chain R₂ (f a) (l.map f) (f b) := by
  induction l generalizing a with
  | nil => exact congrArg f (show a = b from hl)
  | cons x xs ih => exact ⟨h _ _ hl.1, ih hl.2⟩

theorem mono_chain {V : Type*} {R₁ R₂ : V → V → Prop} (h : ∀ x y, R₁ x y → R₂ x y)
    {a b : V} {l : List V} (hl : Chain R₁ a l b) : Chain R₂ a l b := by
  simpa using map_chain id h hl

theorem end_mem {α : Type*} {R : α → α → Prop} {a b : α} {l : List α} (hl : Chain R a l b) :
    b ∈ a :: l := by
  induction l generalizing a with
  | nil => simp [show a = b from hl]
  | cons x xs ih => exact List.mem_cons_of_mem _ (ih hl.2)

variable {V : Type*}

/-- Global data for the discrete cycle argument: which hue is chosen at each
site, the local graph, the path to any neighboring selected hue, and the
missing-side label of each threshold component at that site. -/
structure SiteData (V : Type*) where
  sel : ℂ → V
  code : ℂ → V → Fin 3
  G : ℂ → SimpleGraph V
  strong : ℂ → V → Prop
  route : ℂ → ℂ → List V

namespace SiteData
variable (D : SiteData V)

def tag (x : ℂ) (v : V) : V × Fin 3 := (v, D.code x v)

def start (x : ℂ) := D.tag x (D.sel x)

def path (x y : ℂ) := (D.route x y).map (D.tag x)

structure Valid (δ : ℝ) : Prop where
  path : ∀ x y, dist x y < δ →
    Chain (D.G x).Adj (D.sel x) (D.route x y) (D.sel y)
  heavy : ∀ x y, dist x y < δ → ∀ v ∈ D.sel x :: D.route x y, D.strong x v
  close : ∀ x y, dist x y < δ → ∀ v, D.strong x v → D.code x v = D.code y v
  side : ∀ s x, x ∈ side s → ∀ v, D.strong x v → D.code x v ≠ s

variable {D} {δ : ℝ}

theorem Valid.ends (hD : D.Valid δ) {x y : ℂ} (h : dist x y < δ) :
    Chain (fun _ _ ↦ True) (D.start x) (D.path x y) (D.start y) := by
  have hw := hD.path x y h
  have hv := hD.heavy x y h _ (end_mem hw)
  have he : D.tag x (D.sel y) = D.start y := Prod.ext rfl (hD.close x y h _ hv)
  rw [← he]
  exact map_chain (D.tag x) (fun _ _ _ ↦ trivial) hw

theorem Valid.on_side (hD : D.Valid δ) (s : Fin 3) {x y : ℂ} (hx : x ∈ HNMesh.side s)
    (h : dist x y < δ) : ∀ p ∈ D.start x :: D.path x y, p.2 ≠ s := by
  intro p hp
  have ht : p ∈ (D.sel x :: D.route x y).map (D.tag x) := hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  exact hD.side _ _ hx _ (hD.heavy x y h _ hv)

/-- Two local graphs suffice on a face: the two edges from `a` are routed at
`a`, the edge from `b` is routed at `b`. -/
def Valid.face (hD : D.Valid δ) {a b c : ℂ} (hab : dist a b < δ) (hbc : dist b c < δ)
    (hac : dist a c < δ) :
    LocalFace Prod.fst Prod.snd (D.start a) (D.start b) (D.start c)
      (D.path a b) (D.path b c) (D.path a c) where
  graph := D.G a ⊔ D.G b
  dye := D.code a
  ab := by simpa [start, tag, SiteData.path, List.map_map, Function.comp_def] using
    (mono_chain (R₂ := (D.G a ⊔ D.G b).Adj) (fun _ _ h ↦ Or.inl h) (hD.path _ _ hab))
  bc := by simpa [start, tag, SiteData.path, List.map_map, Function.comp_def] using
    (mono_chain (R₂ := (D.G a ⊔ D.G b).Adj) (fun _ _ h ↦ Or.inr h) (hD.path _ _ hbc))
  ac := by simpa [start, tag, SiteData.path, List.map_map, Function.comp_def] using
    (mono_chain (R₂ := (D.G a ⊔ D.G b).Adj) (fun _ _ h ↦ Or.inl h) (hD.path _ _ hac))
  codeAB := by
    intro p hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (show p ∈ (D.sel a :: D.route a b).map (D.tag a) from hp)
    rfl
  codeAC := by
    intro p hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (show p ∈ (D.sel a :: D.route a c).map (D.tag a) from hp)
    rfl
  codeBC := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (show p ∈ (D.sel b :: D.route b c).map (D.tag b) from hp)
    exact hD.close b a ((_root_.dist_comm b a).trans_lt hab) _ (hD.heavy b c hbc v hv)

variable (D)

def mesh (n : ℕ) : Labels (V × Fin 3) where
  start := fun x y ↦ D.start (site n x y)
  horiz := fun x y ↦ D.path (site n x y) (site n (x+1) y)
  vert := fun x y ↦ D.path (site n x y) (site n x (y+1))
  diag := fun x y ↦ D.path (site n (x+1) y) (site n x (y+1))

/-- Bounded pair of centers at which the union of the associated local graphs
has a cycle. No topological dimension theorems are required. The user may
choose the spacing as finely as desired at this scale. -/
theorem pair_of_mesh (hD : D.Valid δ) (n : ℕ) (hn : 0 < n) (hδ : 2*spacing n < δ) :
    ∃ a ∈ Q, ∃ b ∈ Q, dist a b ≤ 2*spacing n ∧ ¬(D.G a ⊔ D.G b).IsAcyclic := by
  have hH (x y : ℕ) := (dist_horizontal n x y).trans_lt hδ
  have hV (x y : ℕ) := (dist_vertical n x y).trans_lt hδ
  have hDg (x y : ℕ) := (dist_diagonal n x y).trans_lt hδ
  have hE : (D.mesh n).Ends n := ⟨fun x y _ ↦ hD.ends (hH x y),
    fun x y _ ↦ hD.ends (hV x y), fun x y _ ↦ hD.ends (hDg x y)⟩
  have side_at (s : Fin 3) (a : ℂ) (ha : a ∈ side s) : (D.start a).2 ≠ s :=
    hD.on_side s ha (y := a) (by simp; linarith [spacing_nonneg n]) _ (by simp)
  have hB : (D.mesh n).Boundary n Prod.snd :=
    { bot := fun x hx ↦ hD.on_side _ (site_bottom hn hx.le) (hH x 0)
      left := fun y hy ↦ hD.on_side _ (site_left hn hy.le) (hV 0 y)
      slant := fun x y h ↦ hD.on_side _ (site_slant hn (by omega)) (hDg x y)
      source := by
        have h1 := side_at 1 _ (site_left hn (Nat.zero_le n))
        have h2 := side_at 2 _ (site_bottom hn (Nat.zero_le n))
        change (D.start (site n 0 0)).2 = 0
        omega
      target := by
        have h0 := side_at 0 _ (site_slant (x := n) (y := 0) hn (by omega))
        have h2 := side_at 2 _ (site_bottom hn le_rfl)
        change (D.start (site n n 0)).2 = 1
        omega }
  rcases (D.mesh n).exists_cyclic_face hE hB
      (fun x y _ ↦ hD.face (hH x y) (hDg x y) (hV x y))
      (fun x y _ ↦ hD.face (hDg x y) (hH x (y+1)) (hV (x+1) y)) with ⟨x,y,h,hC⟩ | ⟨x,y,h,hC⟩
  · exact ⟨_,site_mem_Q hn (x := x) (y := y) (by omega),
      _,site_mem_Q hn (x := x+1) (y := y) (by omega),dist_horizontal n x y,hC⟩
  · exact ⟨_,site_mem_Q hn (x := x+1) (y := y) (by omega),
      _,site_mem_Q hn (x := x) (y := y+1) (by omega),dist_diagonal n x y,hC⟩
end SiteData

end
end HNMesh
