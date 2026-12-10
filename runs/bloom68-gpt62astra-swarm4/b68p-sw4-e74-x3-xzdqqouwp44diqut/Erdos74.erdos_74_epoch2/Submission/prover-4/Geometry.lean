import FormalConjecturesUtil

/-! # Distance cutoffs for patching graph colorings -/

open SimpleGraph

namespace Erdos74.Geo

variable {V : Type*}

def HasNear (G : SimpleGraph V) (S : Finset V) (x : V) (r : ℕ) : Prop :=
  ∃ t ∈ S, ∃ p : G.Walk x t, p.length ≤ r

private theorem level_exists (G : SimpleGraph V) (S : Finset V) (R : ℕ) (x : V) :
    ∃ n : ℕ, HasNear G S x n ∨ n = R + 1 := ⟨R+1, Or.inr rfl⟩

noncomputable def level (G : SimpleGraph V) (S : Finset V) (R : ℕ) (x : V) : ℕ := by
  classical
  exact Nat.find (level_exists G S R x)

variable {G : SimpleGraph V} {S : Finset V} {x y : V} {R n : ℕ}

theorem HasNear.mono (h : HasNear G S x n) (hn : n ≤ R) : HasNear G S x R := by
  obtain ⟨t, ht, p, hp⟩ := h
  exact ⟨t, ht, p, hp.trans hn⟩

theorem near_of_mem (hx : x ∈ S) : HasNear G S x R :=
  ⟨x, hx, .nil, Nat.zero_le R⟩

theorem level_le_cut : level G S R x ≤ R+1 := by
  classical
  exact Nat.find_min' (level_exists G S R x) (.inr rfl)

theorem HasNear.level_le (h : HasNear G S x n) : level G S R x ≤ n := by
  classical
  exact Nat.find_min' (level_exists G S R x) (.inl h)

theorem level_le_iff (hn : n ≤ R) : level G S R x ≤ n ↔ HasNear G S x n := by
  classical
  refine ⟨fun hx => ?_, fun h => h.level_le⟩
  have hs : HasNear G S x (level G S R x) ∨ level G S R x = R+1 :=
    Nat.find_spec (level_exists G S R x)
  rcases hs with ⟨t,ht,p,hp⟩ | heq
  · exact ⟨t,ht,p,hp.trans hx⟩
  · omega

theorem level_eq_zero_of_mem (hx : x ∈ S) : level G S R x = 0 := by
  apply Nat.le_zero.mp
  apply HasNear.level_le
  exact ⟨x,hx,.nil,le_rfl⟩

theorem level_walk (p : G.Walk x y) : level G S R x ≤ level G S R y + p.length := by
  by_cases h : level G S R y ≤ R
  · obtain ⟨t, ht, q, hq⟩ := (level_le_iff h).1 le_rfl
    apply HasNear.level_le
    refine ⟨t, ht, p.append q, ?_⟩
    rw [Walk.length_append]
    omega
  · exact level_le_cut.trans (by omega)

theorem level_adj (h : G.Adj x y) : level G S R x ≤ level G S R y + 1 := by
  simpa using level_walk (S := S) (R := R) h.toWalk

/-- Pick a sphere separated in level from a finite exceptional set. -/
theorem cleanRadius (T : Finset V) (d : V → ℕ) (w : ℕ) :
    ∃ r ≤ (T.card + 1) * (2*w+1), ∀ v ∈ T, d v + w < r ∨ r + w < d v := by
  classical
  let b := 2*w+1
  have hb : 0 < b := by dsimp [b]; omega
  have hcard : (T.image (fun v => d v / b)).card < (Finset.range (T.card+1)).card := by
    rw [Finset.card_range]; exact Nat.lt_succ_of_le Finset.card_image_le
  obtain ⟨q,hq,hq'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_range] at hq
  refine ⟨q*b+w, ?_, ?_⟩
  · have hh := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hq)
    rw [Nat.succ_mul] at hh
    dsimp [b] at hh ⊢
    omega
  · intro v hv
    have hne : d v / b ≠ q := fun h => hq' (Finset.mem_image.mpr ⟨v,hv,h⟩)
    rcases lt_or_gt_of_ne hne with h | h
    · exact .inl (by have ht := (Nat.div_lt_iff_lt_mul hb).1 h; omega)
    · right
      have h' := (Nat.le_div_iff_mul_le hb).1 (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at h'
      dsimp [b] at h' ⊢
      omega

/-- The truncated-distance ball, as a vertex set for induced subgraphs. -/
def Ball (G : SimpleGraph V) (S : Finset V) (R : ℕ) : Set V :=
  {x | HasNear G S x R}

/-- Viewing the old centers inside the induced core does not increase their number. -/
theorem ball_cover (G : SimpleGraph V) (S : Finset V) (R : ℕ) :
    ∃ T : Finset (Ball G S R), T.card ≤ S.card ∧
    ∀ x : Ball G S R, ∃ t ∈ T, ∃ p : (G.induce (Ball G S R)).Walk x t, p.length ≤ R := by
  classical
  let f : (↑S : Type _) → Ball G S R :=
    fun z => ⟨z.val, near_of_mem z.property⟩
  let T := S.attach.image f
  refine ⟨T, Finset.card_image_le.trans (by simp), ?_⟩
  intro x
  obtain ⟨t, ht, p, hp⟩ : HasNear G S x.val R := x.property
  have hsupport (z : V) (hz : z ∈ p.support) : z ∈ Ball G S R := by
    exact ⟨t, ht, p.dropUntil z hz, (p.length_dropUntil_le_length hz).trans hp⟩
  let t' := f ⟨t, ht⟩
  have ht' : t' ∈ T := Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩
  refine ⟨t', ht', p.induce (Ball G S R) hsupport, ?_⟩
  rw [← Walk.length_map (Embedding.induce _).toHom]
  simpa using hp

/-- Separate the boundary of a smaller ball from the exceptional centers in the larger one. -/
theorem ball_separate (G : SimpleGraph V) (S : Finset V) (R w : ℕ) (T : Finset (Ball G S R))
    (hR : (T.card+1)*(2*w+1) ≤ R) :
    ∃ r ≤ R, ∀ {x : Ball G S R} {y : V}, G.Adj x.val y → HasNear G S x.val r →
      ¬ HasNear G S y r → ¬ HasNear (G.induce (Ball G S R)) T x w := by
  obtain ⟨r,hr,hband⟩ := cleanRadius T (fun x => level G S R x.val) w
  replace hr := hr.trans hR
  refine ⟨r, hr, ?_⟩
  intro x y hxy hx hy hbad
  have hlx := hx.level_le (R := R)
  have hly : ¬ level G S R y ≤ r := mt (level_le_iff hr).1 hy
  have hdist := level_adj (S := S) (R := R) hxy.symm
  have hl : level G S R x.val = r := by omega
  obtain ⟨t,ht,p,hp⟩ := hbad
  let q : G.Walk x.val t.val := p.map (Embedding.induce _).toHom
  have hlen : q.length = p.length := Walk.length_map (Embedding.induce _).toHom p
  have hq : q.length ≤ w := hlen ▸ hp
  have hle : level G S R x.val ≤ level G S R t.val + q.length := level_walk q
  have hge : level G S R t.val ≤ level G S R x.val + q.length := by
    simpa only [Walk.length_reverse] using level_walk (S := S) (R := R) q.reverse
  rcases hband t ht with h | h <;> omega

end Erdos74.Geo
