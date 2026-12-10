import Submission.Basic

/-! # Short simple paths from vertex expansion

Balls are defined by bounded walks in the graph induced on the *remaining* vertices.
After two balls meet, we erase loops from the concatenated walk, retaining both the
length bound and the ambient finset in `PathIn`.
-/

namespace EG.Routing
noncomputable section
open Finset
open ElementaryBucketSampling (ext)
variable {V : Type*} [DecidableEq V]

/-- Radius used for expansion at rate `α/2`. -/
def radius (n : ℕ) (α : ℝ) : ℕ := ⌈4 * Real.log (2*(n:ℝ)) / α⌉₊

/-- The path budget counts edges, not vertices. -/
def lengthBound (n : ℕ) (α : ℝ) : ℕ := 2 * radius n α

def ShortPath (E : Edges V) (Q : Finset V) (ℓ : ℕ) (x y : V) (l : List V) : Prop :=
  PathIn E Q x y l ∧ l.length ≤ ℓ + 1

theorem ShortPath.mono {E E' : Edges V} {T Q : Finset V} {ℓ : ℕ} {x y : V} {l : List V}
    (h : ShortPath E T ℓ x y l) (hE : E ⊆ E') (hQ : T ⊆ Q) : ShortPath E' Q ℓ x y l := by
  obtain ⟨⟨ha,hb,hn,hv,he⟩,hl⟩ := h
  exact ⟨⟨ha,hb,hn,hv.trans hQ,he.trans hE⟩,hl⟩

theorem ShortPath.card_edges_le {E : Edges V} {T : Finset V} {ℓ : ℕ} {x y : V} {l : List V}
    (h : ShortPath E T ℓ x y l) : (pedges l).card ≤ ℓ := by
  refine List.toFinset_card_le _ |>.trans ?_
  rw [List.length_zipWith, List.length_tail]
  have := h.2
  omega

private def graph (E : Edges V) (T : Finset V) : SimpleGraph V where
  Adj x y := x ∈ T ∧ y ∈ T ∧ x ≠ y ∧ s(x,y) ∈ E
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.1.symm,Sym2.eq_swap ▸ h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

private theorem support_subset {E : Edges V} {T : Finset V} {x y : V}
    (w : (graph E T).Walk x y) (hx : x ∈ T) : w.support.toFinset ⊆ T := by
  induction w with
  | nil => simpa using hx
  | cons h p ih => simpa only [SimpleGraph.Walk.support_cons,List.toFinset_cons,insert_subset_iff]
                     using And.intro hx (ih h.2.1)

private theorem shortPath_of_walk {E : Edges V} {T : Finset V} {x y : V} {ℓ : ℕ}
    (w : (graph E T).Walk x y) (hx : x ∈ T) (hw : w.length ≤ ℓ) :
    ∃ l, ShortPath E T ℓ x y l := by
  let p := w.bypass
  refine ⟨p.support, ⟨?_, ?_, w.bypass_isPath.support_nodup, support_subset p hx, ?_⟩, ?_⟩
  · rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
  · rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
  · rw [pedges, ← SimpleGraph.Walk.edges_eq_zipWith_support]
    intro e; induction e using Sym2.inductionOn with
    | _ a b => exact fun he => (p.adj_of_mem_edges (List.mem_toFinset.mp he)).2.2.2
  · rw [p.length_support]; exact Nat.add_le_add_right (w.length_bypass_le_length.trans hw) 1

open Classical in
private def ball (E : Edges V) (T : Finset V) (x : V) (r : ℕ) : Finset V :=
  T.filter fun z => ∃ w : (graph E T).Walk z x, w.length ≤ r

omit [DecidableEq V] in
private lemma ball_mono {E : Edges V} {T : Finset V} {x : V} {i j : ℕ} (h : i ≤ j) :
    ball E T x i ⊆ ball E T x j := by
  classical
  intro z hz; obtain ⟨hz,w,hw⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,w,hw.trans h⟩

omit [DecidableEq V] in
private lemma center_mem_ball (E : Edges V) {T : Finset V} {x : V} (hx : x ∈ T) (r : ℕ) :
    x ∈ ball E T x r := by
  classical
  exact mem_filter.mpr ⟨hx, .nil, Nat.zero_le _⟩

private lemma ball_union_ext (E : Edges V) (Q T : Finset V) (x : V) (k : ℕ) :
    ball E T x k ∪ ext (nb E Q) T (ball E T x k) ⊆ ball E T x (k+1) := by
  classical
  apply union_subset (ball_mono (Nat.le_succ _))
  intro z hz
  obtain ⟨hN,hout⟩ := mem_inter.mp hz
  obtain ⟨v,hv,hzv⟩ := mem_biUnion.mp hN
  obtain ⟨hvT,w,hw⟩ := mem_filter.mp hv
  obtain ⟨hzT,hnz⟩ := mem_sdiff.mp hout
  have hne : z ≠ v := fun he => hnz (he ▸ hv)
  have hAdj : (graph E T).Adj z v := ⟨hzT,hvT,hne,Sym2.eq_swap ▸ (mem_filter.mp hzv).2⟩
  exact mem_filter.mpr ⟨hzT, .cons hAdj w, Nat.succ_le_succ hw⟩

private lemma ball_large {E : Edges V} {Q T : Finset V} {x : V} {α : ℝ} {r : ℕ}
    (hx : x ∈ T) (hα : 0 < α) (hpow : sz T < (1+α/2)^r)
    (hG : ∀ S ⊆ T, S.Nonempty → 2*sz S ≤ sz T → (α/2)*sz S ≤ sz (ext (nb E Q) T S)) :
    sz T < 2 * sz (ball E T x r) := by
  classical
  let B := ball E T x
  by_contra! hsmall
  have hgrow (k : ℕ) (hk : k ≤ r) : (1+α/2) * sz (B k) ≤ sz (B (k+1)) := by
    have hle : sz (B k) ≤ sz (B r) := Nat.cast_le.mpr (card_le_card (ball_mono hk))
    have h₁ := hG (B k) (filter_subset _ _) ⟨x,center_mem_ball E hx k⟩
      (by change 2*sz (B r) ≤ _ at hsmall; linarith)
    have hd : Disjoint (B k) (ext (nb E Q) T (B k)) := disjoint_left.mpr fun _ h hb =>
      (mem_sdiff.mp (mem_inter.mp hb).2).2 h
    have hc := card_le_card (ball_union_ext E Q T x k)
    change ((B k) ∪ ext (nb E Q) T (B k)).card ≤ (B (k+1)).card at hc
    rw [card_union_of_disjoint hd] at hc
    have hc' : sz (B k) + sz (ext (nb E Q) T (B k)) ≤ sz (B (k+1)) := by
      simp only [EG.sz, ElementaryBucketSampling.sz]; exact_mod_cast hc
    linarith only [hc',h₁]
  have hlow (k : ℕ) (hk : k ≤ r) : (1+α/2)^k ≤ sz (B k) := by
    induction k with
    | zero =>
      rw [pow_zero]; have h := card_pos.mpr (show (B 0).Nonempty from ⟨x,center_mem_ball E hx 0⟩)
      change 1 ≤ ((B 0).card:ℝ); exact_mod_cast h
    | succ k ih =>
      rw [pow_succ']; have hk' := Nat.le_of_succ_le hk
      exact (mul_le_mul_of_nonneg_left (ih hk') (by positivity)).trans (hgrow k hk')
  have hsub : sz (B r) ≤ sz T := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  exact (not_lt_of_ge ((hlow r le_rfl).trans hsub)) hpow

/-- The chosen radius suffices even before using the factor two in the half-order test. -/
theorem pow_radius_large {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    (n:ℝ) < (1+α/2)^(radius n α) := by
  have hbase : 0 < 1+α/2 := by positivity
  have hlog : α/4 ≤ Real.log (1+α/2) := by
    apply le_trans _ (Real.le_log_one_add_of_nonneg (by positivity : 0 ≤ α/2))
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hα1 hα.le,hα.le]
  have hrad := (div_le_iff₀ hα).mp (Nat.le_ceil (4*Real.log (2*(n:ℝ))/α))
  change _ ≤ (radius n α : ℝ) * α at hrad
  have h : Real.log (2*(n:ℝ)) ≤ Real.log ((1+α/2)^radius n α) := by
    rw [Real.log_pow]; linarith only [hrad,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (radius n α) : (0:ℝ) ≤ _)]
  have h2 := (Real.log_le_log_iff (by positivity) (pow_pos hbase _)).mp h
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  exact lt_of_lt_of_le (by linarith only [hnR]) h2

/-- Every two vertices in the remaining expander `T` have a short simple path in `T`.
The outer ambient set `Q` in `nb` need not be replaced by the entire vertex type. -/
theorem shortPath_of_expansion {E : Edges V} {Q T : Finset V} {n : ℕ} {α : ℝ}
    (hTn : T.card ≤ n) (hα : 0 < α) (hα1 : α ≤ 1)
    (hG : ∀ S ⊆ T, S.Nonempty → 2*sz S ≤ sz T → (α/2)*sz S ≤ sz (ext (nb E Q) T S))
    {x y : V} (hx : x ∈ T) (hy : y ∈ T) : ∃ l, ShortPath E T (lengthBound n α) x y l := by
  classical
  let r := radius n α
  have hn := (card_pos.mpr (show T.Nonempty from ⟨x,hx⟩)).trans_le hTn
  have hpow : sz T < (1+α/2)^r := (Nat.cast_le.mpr hTn).trans_lt (pow_radius_large hn hα hα1)
  have hxB := ball_large hx hα hpow hG
  have hyB := ball_large hy hα hpow hG
  have meet : ¬ Disjoint (ball E T x r) (ball E T y r) := by
    intro hd
    have h := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
      (ball E T x r ∪ ball E T y r) ⊆ T)
    rw [card_union_of_disjoint hd] at h
    have h' : sz (ball E T x r) + sz (ball E T y r) ≤ sz T := by
      simp only [EG.sz, ElementaryBucketSampling.sz]; exact_mod_cast h
    linarith only [h',hxB,hyB]
  obtain ⟨z,hzx,hzy⟩ := not_disjoint_iff.mp meet
  obtain ⟨_,wx,hwx⟩ := mem_filter.mp hzx
  obtain ⟨_,wy,hwy⟩ := mem_filter.mp hzy
  apply shortPath_of_walk (wx.reverse.append wy) hx
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  change _ ≤ 2*r; omega

end
end EG.Routing
