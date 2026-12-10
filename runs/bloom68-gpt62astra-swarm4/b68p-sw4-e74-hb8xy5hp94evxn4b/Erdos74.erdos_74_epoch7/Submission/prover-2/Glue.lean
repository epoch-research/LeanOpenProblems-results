import FormalConjecturesUtil

/-!
## Local repair of nearly proper colorings

Around any finite set of defective vertices we examine concentric balls. If the
large ball has a 2-coloring with *fewer* defects, its repaired 4-coloring can
be spliced to the original coloring across an annulus free from these defects.
-/

namespace E74
open SimpleGraph

variable {V : Type*}

def Near (G : SimpleGraph V) (S : Finset V) (r : ℕ) (x : V) : Prop :=
  ∃ b ∈ S, ∃ p : G.Walk b x, p.length ≤ r

def Good (G : SimpleGraph V) (U : Set V) (p : V → Bool) (S : Finset V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ U → y ∈ U → G.Adj x y → p x = p y → x ∈ S ∧ y ∈ S

def radius : ℕ → ℕ
  | 0 => 0
  | k + 1 => (2 * radius k + 5) * (k + 2)

def Shrink (G : SimpleGraph V) :=
  ∀ k (S : Finset V), S.card ≤ k + 1 → ∃ (T : Finset V) (p : V → Bool),
    T.card ≤ k ∧ Good G {x | Near G S (radius (k + 1)) x} p T

variable {G : SimpleGraph V} {S : Finset V} {r : ℕ} {x y : V}

theorem Near.of_mem (h : x ∈ S) : Near G S r x := ⟨x, h, .nil, Nat.zero_le _⟩

theorem Near.mono (h : Near G S r x) {r' : ℕ} (hr : r ≤ r') : Near G S r' x := by
  obtain ⟨b, hb, p, hp⟩ := h
  exact ⟨b,hb,p,hp.trans hr⟩

private theorem existsHeight (G : SimpleGraph V) (S : Finset V) (r : ℕ) (x : V) :
    ∃ h : ℕ, h = r + 1 ∨ Near G S h x := ⟨_, Or.inl rfl⟩

open scoped Classical in
private noncomputable def height (G : SimpleGraph V) (S : Finset V) (r : ℕ) (x : V) : ℕ :=
  Nat.find (existsHeight G S r x)

private theorem height_bound : height G S r x ≤ r+1 := by
  classical
  apply Nat.find_min' (existsHeight G S r x) (Or.inl rfl)

private theorem height_le_of_near {s : ℕ} (h : Near G S s x) : height G S r x ≤ s := by
  classical
  apply Nat.find_min' (existsHeight G S r x) (Or.inr h)

private theorem near_of_height (h : height G S r x ≤ r) : Near G S (height G S r x) x := by
  classical
  rcases Nat.find_spec (existsHeight G S r x) with hn|hn
  · change height G S r x = r+1 at hn
    omega
  · exact hn

private theorem height_eq_zero_of_mem (h : x ∈ S) : height G S r x = 0 :=
  Nat.eq_zero_of_le_zero (height_le_of_near (s := 0) (.of_mem h))

private theorem height_adj (h : G.Adj x y) : height G S r y ≤ height G S r x + 1 := by
  by_cases h' : height G S r x ≤ r
  · obtain ⟨b,hb,p,hp⟩ := near_of_height h'
    exact height_le_of_near ⟨b,hb,p.concat h, by simpa using Nat.succ_le_succ hp⟩
  · exact (height_bound (G:=G) (S:=S) (r:=r) (x:=y)).trans (by omega)

private theorem height_walk (p : G.Walk x y) : height G S r y ≤ height G S r x + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hb := height_adj (S:=S) (r:=r) hab
    simp only [Walk.length_cons]
    omega

/-- A clean layer away from all the indicated levels. -/
private theorem exists_clean_layer (k : ℕ) (T : Finset V) (hT : T.card ≤ k) (d : V → ℕ) :
    ∃ l, 0 < l ∧ l < radius (k+1) ∧ ∀ a ∈ T,
      d a + radius k + 1 < l ∨ l + radius k + 1 < d a := by
  classical
  let L := 2 * radius k + 5
  have hL : 0 < L := Nat.zero_lt_succ _
  let levels := T.image (fun a => d a / L)
  have hcard : levels.card < (Finset.range (k+1)).card := by
    simpa only [Finset.card_range] using Nat.lt_succ_of_le (Finset.card_image_le.trans hT : levels.card ≤ k)
  obtain ⟨j,hj,hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hjk : j < k+1 := Finset.mem_range.mp hj
  refine ⟨j*L + radius k + 2, by omega, ?_, ?_⟩
  · change j*L + radius k + 2 < L * (k+2)
    have hmul := Nat.mul_le_mul_right L (show j+1 ≤ k+2 by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k+2)] at hmul
    dsimp [L] at *
    omega
  · intro a ha
    have hne : d a / L ≠ j := fun h => hj' <| Finset.mem_image.mpr ⟨a,ha,h⟩
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · left
      have h := (Nat.div_lt_iff_lt_mul hL).mp hlt
      omega
    · right
      have h := (Nat.le_div_iff_mul_le hL).mp (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at h
      dsimp [L] at *
      omega

/-- Repair a 2-coloring with defects contained in `S`, preserving the old
coloring outside a bounded neighborhood of `S`. -/
private theorem repair (hs : Shrink G) (b : ℕ) :
    ∀ (U : Set V) (p : V → Bool) (S : Finset V), S.card ≤ b → Good G U p S →
    ∃ c : V → Bool × Bool,
      (∀ ⦃x y⦄, x ∈ U → y ∈ U → G.Adj x y → c x ≠ c y) ∧
      ∀ x, ¬ Near G S (radius b) x → c x = (false,p x) := by
  classical
  induction b with
  | zero =>
    intro U p S hS hg
    have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨fun x => (false,p x), ?_, fun _ _ => rfl⟩
    intro x y hx hy ha hp
    have hm := (hg hx hy ha (congrArg Prod.snd hp)).1
    simp [he] at hm
  | succ k ih =>
    intro U p S hS hg
    obtain ⟨T,q,hT,hq⟩ := hs k S hS
    let N : Set V := {x | Near G S (radius (k+1)) x}
    obtain ⟨q',hprop,hstay⟩ := ih N q T hT hq
    let d := height G S (radius (k+1))
    obtain ⟨l,hl0,hlR,hgap⟩ := exists_clean_layer k T hT d
    have hN {x} (h : d x ≤ l) : x ∈ N := by
      have h' : d x ≤ radius (k+1) := h.trans hlR.le
      exact (near_of_height h').mono h'
    have hgap' {x} (h₁ : l ≤ d x + 1) (h₂ : d x ≤ l + 1) :
        q' x = (false, q x) := by
      apply hstay x
      intro hn
      obtain ⟨a,ha,w,hw⟩ := hn
      have hxy : d x ≤ d a + w.length := height_walk w
      have hyx : d a ≤ d x + w.length := by simpa using (height_walk (S:=S) (r:=radius (k+1)) w.reverse)
      rcases hgap a ha with h|h <;> omega
    have hp {x y} (hx : x ∈ U) (hy : y ∈ U) (ha : G.Adj x y) (h : 0 < d x) :
        p x ≠ p y := by
      intro h'
      have : d x = 0 := height_eq_zero_of_mem (hg hx hy ha h').1
      omega
    let c (x : V) : Bool × Bool :=
      if d x < l then q' x else if d x = l then (true,p x) else (false,p x)
    refine ⟨c, ?_, ?_⟩
    · intro x y hx hy ha
      have hxy : d y ≤ d x + 1 := height_adj ha
      have hyx : d x ≤ d y + 1 := height_adj ha.symm
      rcases lt_trichotomy (d x) l with h₁|h₁|h₁ <;>
        rcases lt_trichotomy (d y) l with h₂|h₂|h₂
      · simpa [c,h₁,h₂] using hprop (hN h₁.le) (hN h₂.le) ha
      · simp [c,h₁,h₂,hgap' (x:=x) (by omega) (by omega)]
      · omega
      · simp [c,h₁,h₂,hgap' (x:=y) (by omega) (by omega)]
      · simpa [c,h₁,h₂] using hp hx hy ha (by omega)
      · simp [c,h₁,not_lt.mpr h₂.le,ne_of_gt h₂]
      · omega
      · simp [c,h₂,not_lt.mpr h₁.le,ne_of_gt h₁]
      · simpa [c,not_lt.mpr h₁.le,ne_of_gt h₁,not_lt.mpr h₂.le,ne_of_gt h₂]
          using hp hx hy ha (by omega)
    · intro x hx
      have hx' : l < d x := lt_of_not_ge (fun h => hx (hN h))
      simp [c,not_lt.mpr hx'.le,ne_of_gt hx']

theorem colorable_of_shrink [Finite V] (hs : Shrink G) : G.Colorable 4 := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨c,hc,_⟩ := repair hs _ Set.univ (fun _ => false) Finset.univ le_rfl (by simp [Good])
  let C : G.Coloring (Bool × Bool) := Coloring.mk c (fun h => hc (Set.mem_univ _) (Set.mem_univ _) h)
  simpa using C.colorable

/-- The walks certifying membership of the ball live in the ball itself. -/
theorem induced_near_cover (G : SimpleGraph V) (S : Finset V) (r : ℕ) :
    let U : Set V := {x | Near G S r x}
    ∃ s : Finset U, s.card ≤ S.card ∧ ∀ x : U,
      ∃ a ∈ s, ∃ p : (G.induce U).Walk a x, p.length ≤ r := by
  classical
  let U : Set V := {x | Near G S r x}
  let f (b : ↥S) : U := ⟨b.1, Near.of_mem b.2⟩
  refine ⟨S.attach.image f, (Finset.card_image_le).trans (by simp), ?_⟩
  intro x
  obtain ⟨b,hb,p,hp⟩ : Near G S r x.val := x.property
  let b' : ↥S := ⟨b,hb⟩
  have hsupp (z : V) (hz : z ∈ p.support) : z ∈ U :=
    ⟨b,hb,p.takeUntil z hz,(p.length_takeUntil_le_length hz).trans hp⟩
  refine ⟨f b',Finset.mem_image.mpr ⟨b',S.mem_attach _,rfl⟩,p.induce U hsupp,?_⟩
  have H := congrArg Walk.length (p.map_induce (s:=U) hsupp)
  simpa only [Walk.length_map] using H.le.trans hp

end E74
