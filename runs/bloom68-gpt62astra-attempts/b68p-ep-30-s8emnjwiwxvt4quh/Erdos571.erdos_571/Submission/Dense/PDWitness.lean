import Submission.Dense.PDDense
import Submission.Dense.PDSync
import Submission.Algebraic.BCLower

/-! # Balanced realizability in BC coordinates

Only an *upper* estimate is part of a witness. We recover the matching lower
estimate for all large powers from `BC.balanced_power_lower`, both before and
after densifying. No assumption that the densified page is a tree. -/
namespace PP.PD
open BC SimpleGraph Filter Asymptotics Finset
noncomputable section
open Classical

structure Witness {r a : ℕ} (T : SimpleGraph (Vertex r a)) (b : ℕ) : Prop where
  nonroots_pos : 0 < a
  le_edges : a ≤ b
  connected : T.Connected
  bipartite : T.IsBipartite
  edges : T.edgeFinset.card=b
  balanced : Balanced T b
  upper : ∃ L : ℕ, ∀ t > L, Upper (power T t) (2-(a : ℝ)/b)

/-- The parameter is the *defect* `x=2-α`, not the excess `β=α-1`. -/
def RootedAt (x : ℝ) : Prop := ∃ (r a b : ℕ) (T : SimpleGraph (Vertex r a)), Witness T b ∧ (a : ℝ)/b=x

abbrev BalancedExcess (β : ℚ) := RootedAt (1-(β:ℝ))

abbrev TargetAt (s : ℝ) := ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
  (fun n : ℕ => (extremalNumber n G : ℝ)) =Θ[atTop] (fun n => (n : ℝ)^s)

theorem exists_proper {W : Type} {H : SimpleGraph W} (h : H.IsBipartite) : ∃ c : W → Bool, Proper H c := by
  obtain ⟨col⟩ := h; exact ⟨fun v => finTwoEquiv (col v),fun _ _ h => finTwoEquiv.injective.ne (col.valid h)⟩

variable {r a b : ℕ} {T : SimpleGraph (Vertex r a)}

/-- With the BC definition and the *actual* total edge count, testing all
nonroots forces the old root set to be independent. Hence keeping all old
edges in `densePage` really does keep no edges internal to the roots. -/
theorem Witness.roots_independent (S : Witness T b) (i j : Fin r) : ¬ T.Adj (.inl i) (.inl j) := by
  have h := S.balanced univ
  rw [card_univ,Fintype.card_fin,Nat.mul_comm b] at h
  have eq : incident T univ = T.edgeFinset := eq_of_subset_of_card_le (filter_subset ..)
    (S.edges ▸ Nat.le_of_mul_le_mul_left h S.nonroots_pos)
  intro adj
  have hm : s(Sum.inl i, Sum.inl j) ∈ T.edgeFinset := mem_edgeFinset.mpr adj
  rw [← eq] at hm; obtain ⟨n,_,hn⟩ := (mem_filter.mp hm).2
  simp [Sym2.mem_iff] at hn

theorem Witness.lower (S : Witness T b) : ∃ L : ℕ, ∀ t > L,
    (fun n : ℕ => (n:ℝ)^(2-(a:ℝ)/b)) =O[atTop] (fun n => (extremalNumber n (power T t):ℝ)) := by
  have hb := S.nonroots_pos.trans_le S.le_edges
  obtain ⟨v,w,h⟩ := ne_bot_iff_exists_adj.mp (edgeFinset_nonempty.mp (card_pos.mp (S.edges ▸ hb)))
  let _ : Nontrivial (Vertex r a) := ⟨v,w,h.ne⟩
  exact balanced_power_lower S.nonroots_pos hb.ne' (S.le_edges.trans (Nat.le_add_right ..)) T S.edges S.balanced
    S.connected.preconnected.exists_adj_of_nontrivial

theorem Witness.theta (S : Witness T b) : ∃ L : ℕ, ∀ t > L,
    (fun n : ℕ => (extremalNumber n (power T t):ℝ)) =Θ[atTop] (fun n => (n:ℝ)^(2-(a:ℝ)/b)) := by
  obtain ⟨U,hu⟩ := S.upper; obtain ⟨D,hd⟩ := S.lower
  exact ⟨max U D,fun t ht => ⟨hu t ((le_max_left ..).trans_lt ht),hd t ((le_max_right ..).trans_lt ht)⟩⟩

theorem step_defect {a b : ℕ} (hb : 0 < b) : (a:ℝ)/(b+a:ℕ)=((a:ℝ)/b)/(1+(a:ℝ)/b) := by
  have nb : (b:ℝ)≠0 := Nat.cast_ne_zero.mpr hb.ne'
  push_cast; rw [add_div' _ _ _ nb,div_div_div_cancel_right₀ nb,one_mul]

/-- The exact density and every hypothesis needed for another step. For a
nonempty root set the same power works; the `2*t` fallback only handles an
empty old root set. Unused new roots were omitted in `densePage`. -/
theorem Witness.densify (S : Witness T b) (c : Vertex r a → Bool) (hc : Proper T c) :
    Witness (densePage c T) (b+a) := by
  obtain ⟨L,bound⟩ := S.upper
  have hb := S.nonroots_pos.trans_le S.le_edges
  have hx : 0 < (a:ℝ)/b := div_pos (Nat.cast_pos.mpr S.nonroots_pos) (Nat.cast_pos.mpr hb)
  have hx1 : (a:ℝ)/b ≤ 1 := (div_le_one (Nat.cast_pos.mpr hb)).mpr (Nat.cast_le.mpr S.le_edges)
  refine ⟨S.nonroots_pos,by omega,densePage_connected c S.connected,densePage_bipartite c hc,
    (densePage_edges c T).trans (congrArg (·+a) S.edges),densePage_balanced c S.balanced,L,?_⟩
  intro t ht; rw [step_defect hb]
  by_cases hr : 0 < r
  · exact densePage_upper c S.connected hc hr (by omega) hx hx1 (bound t ht)
  · exact (upper_of_window (power_window S.connected hc (by omega : 0 < t)) hx hx1 (bound (2*t) (by omega))).of_contained
      (densePage_power_le_join c T t)

theorem RootedAt.densify {x : ℝ} (h : RootedAt x) : RootedAt (x/(1+x)) := by
  obtain ⟨r,a,b,T,S,rfl⟩ := h; obtain ⟨c,hc⟩ := exists_proper S.bipartite
  exact ⟨_,a,b+a,_,S.densify c hc,step_defect (S.nonroots_pos.trans_le S.le_edges)⟩

/-- Choose a single power *before* the order tends to infinity, and relabel
its ordinary graph (including all shared roots) on `Fin q`. -/
theorem RootedAt.target {x : ℝ} (h : RootedAt x) : TargetAt (2-x) := by
  obtain ⟨r,a,b,T,S,rfl⟩ := h; obtain ⟨L,bound⟩ := S.theta
  let t := L+1
  let H := power T t
  let f : Vertex r (t*a) ≃ Fin (r+t*a) := finSumFinEquiv
  let iso : H ≃g H.map f := Iso.map f H
  refine ⟨_,_,Colorable.of_hom iso.symm.toHom (power_bipartite S.bipartite t),?_⟩
  simpa only [← extremalNumber_congr_right iso] using bound t (Nat.lt_succ_self L)

end
end PP.PD
