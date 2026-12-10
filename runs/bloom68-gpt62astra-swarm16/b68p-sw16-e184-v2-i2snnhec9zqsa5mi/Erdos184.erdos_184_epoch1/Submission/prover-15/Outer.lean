import Submission.Posa
import Submission.Support

/-! # Reduction to a near-dense one-sided patch

Weights `1/d^(1000/999)` allow a bounded lifetime budget at each vertex.  One rotation
set either pays for a whole cycle, or exposes a patch with nearly linear degrees.
-/
namespace Erdos184.Outer
open SimpleGraph Reduction Finset
open scoped Classical
universe u

/-- The local elimination statement needed below. -/
def Patch (C N₀ : ℕ) : Prop := ∀ {U : Type u} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) (S : Finset U), N₀ ≤ Fintype.card U → Fintype.card U ≤ 8 * S.card →
    (∀ v ∈ S, Fintype.card U ^ 999 ≤ G.degree v ^ 1000) →
    ∃ A ⊆ S, S.card ≤ 2^17 * A.card ∧ ∃ H ≤ G, Good H (C * Fintype.card U) ∧
      (∀ u ∈ A, ∀ v, G.Adj u v → H.Adj u v)

private noncomputable def w (d : ℕ) : ℝ := ((d : ℝ) ^ (1000/999 : ℝ))⁻¹
private noncomputable def p (d : ℕ) : ℝ := ∑ i ∈ Icc 1 d, w i
private noncomputable def P {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := ∑ v, p (G.degree v)

private lemma wnn (d : ℕ) : 0 ≤ w d := by unfold w; positivity
private lemma pnn (d : ℕ) : 0 ≤ p d := Finset.sum_nonneg fun i _ => wnn i
private lemma pm : Monotone p := fun i j hij => Finset.sum_le_sum_of_subset_of_nonneg
  (Finset.Icc_subset_Icc_right hij) fun k _ _ => wnn k
private lemma p_step {i j : ℕ} (h : i < j) : w j ≤ p j - p i := by
  cases j with
  | zero => omega
  | succ j =>
    have hle := pm (show i ≤ j by omega)
    have hstep : p (j+1) = p j + w (j+1) := Finset.sum_Icc_succ_top (by omega) w
    linarith
private lemma p_ge_one {j : ℕ} (hj : 0 < j) : 1 ≤ p j := by
  have h : p 1 = 1 := by simp [p,w]
  rw [←h]; exact pm hj

private lemma Punif {V : Type*} [Fintype V] (G : SimpleGraph V) :
    P G ≤ (∑' i : ℕ, w i) * Fintype.card V := by
  have sw : Summable w := Real.summable_nat_rpow_inv.mpr (by norm_num)
  simpa [P, p, mul_comm] using (sum_le_sum (s := (univ : Finset V)) (fun (v : V) _ =>
    sw.sum_le_tsum (Icc 1 (G.degree v)) (fun i _ => wnn i)))

variable {V : Type u} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
private lemma cost_lower (hFG : F ≤ G) (s : Finset V) :
    ∑ v ∈ s, (p (G.degree v) - p (F.degree v)) ≤ P G - P F := by
  unfold P; rw [←Finset.sum_sub_distrib]
  exact sum_le_univ_sum_of_nonneg fun v => sub_nonneg.mpr (pm (degree_le_of_le hFG))

private lemma degree_drop (hFG : F ≤ G) {v u : V} (ha : F.Adj v u) :
    (G \ F).degree v < G.degree v := by
  classical
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (fun _ h => ?_)).mpr
  · exact ⟨u, (G.mem_neighborFinset _ _).mpr (hFG ha), fun hn => ((G \ F).mem_neighborFinset _ _ |>.mp hn).2 ha⟩
  · exact (G.mem_neighborFinset _ _).mpr (((G \ F).mem_neighborFinset _ _ |>.mp h).1)

private lemma has_degree (r : ℕ) (hr : 0 < r) {v : V} (hd : 0 < G.degree v)
    (h : w (G.degree v) ≤ (r : ℝ)⁻¹) : r ^ 999 ≤ G.degree v ^ 1000 := by
  have hp : 0 < ((G.degree v : ℕ) : ℝ) := by exact_mod_cast hd
  have dq : (0 : ℝ) < (G.degree v : ℝ) ^ (1000/999 : ℝ) := Real.rpow_pos_of_pos hp _
  have e : (r : ℝ) ≤ (G.degree v : ℝ) ^ (1000/999 : ℝ) := (inv_le_inv₀ dq (by exact_mod_cast hr)).mp h
  have e' := pow_le_pow_left₀ (by positivity) e 999
  rw [←Real.rpow_mul_natCast (by positivity), show (1000/999 : ℝ) * (999 : ℕ) = ↑(1000 : ℕ) by norm_num, Real.rpow_natCast] at e'
  exact_mod_cast e'

private lemma good_of_cycle {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    Good c.toSubgraph.spanningCoe 1 := by
  classical
  let K := c.toSubgraph.spanningCoe
  let X : K.Subgraph := { c.toSubgraph with adj_sub := fun h => h }
  have ex : X.edgeSet = K.edgeSet := c.toSubgraph.edgeSet_spanningCoe.symm
  refine ⟨{X}, ?_,⟨?_,?_⟩, by simp⟩
  · intro Y hY; obtain rfl := Finset.mem_singleton.mp hY; exact piece_of_cycle hc
  · simp
  · simp [ex,K]

private lemma drop_cycle {v : V} {c : G.Walk v v} (hc : c.IsCycle) (u : V) (hu : u ∈ c.support) :
    (G \ c.toSubgraph.spanningCoe).degree u < G.degree u := by

  obtain ⟨a,b,_,h⟩ := Set.ncard_eq_two.mp (hc.ncard_neighborSet_toSubgraph_eq_two hu)
  have h' : a ∈ c.toSubgraph.neighborSet u := by simp [h]
  exact degree_drop c.toSubgraph.spanningCoe_le (show c.toSubgraph.spanningCoe.Adj u a from h')

private lemma retire_cost (hFG : F ≤ G) (A : Finset V)
    (active : ∀ v ∈ A, 0 < G.degree v)
    (sat : ∀ v ∈ A, ∀ u, ¬ F.Adj v u) :
    (A.card : ℝ) ≤ P G - P F := by
  classical
  apply le_trans _ (cost_lower hFG A)
  calc (A.card : ℝ) = ∑ _ ∈ A, (1 : ℝ) := by simp
    _ ≤ _ := sum_le_sum (fun v hv => by
      have hz : F.degree v = 0 := (Nat.eq_zero_of_not_pos (fun h => by
        obtain ⟨u,hu⟩ := (F.degree_pos_iff_exists_adj _).mp h
        exact sat v hv u hu))
      change 1 ≤ p (G.degree v) - p (F.degree v)
      rw [hz]; simpa [p] using p_ge_one (active v hv))


private lemma high_set (R : Finset V) (active : ∀v∈R, 0 < G.degree v) (n : ℕ) (hn : 0 < n)
    (hnr : n ≤ 3 * R.card) (light : ∑ v ∈ R, w (G.degree v) < 1/6) :
    ∃ S ⊆ R, n ≤ 8*S.card ∧ (∀v∈S, n^999 ≤ G.degree v^1000) := by
  classical
  let S := R.filter fun v => w (G.degree v) ≤ (n : ℝ)⁻¹
  have sr : S ⊆ R := Finset.filter_subset _ _
  refine ⟨S,sr,?_,fun v hv => has_degree n hn (active v (sr hv)) (Finset.mem_filter.mp hv).2⟩
  have hb : ((R \ S).card : ℝ) * (n : ℝ)⁻¹ ≤ ∑ v ∈ R, w (G.degree v) := by
    calc ((R \ S).card : ℝ) * (n : ℝ)⁻¹ = ∑ _ ∈ R \ S, (n : ℝ)⁻¹ := by simp
      _ ≤ ∑ v ∈ R \ S, w (G.degree v) := sum_le_sum fun v hv => by
        have hv' := Finset.mem_sdiff.mp hv
        have := hv'.2
        simp only [S, Finset.mem_filter, hv'.1, true_and, not_le] at this
        exact this.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => wnn _
  have hns : 6 * (R\S).card ≤ n := by
    have h := (mul_inv_le_iff₀ (show 0<(n:ℝ) by exact_mod_cast hn)).mp (hb.trans light.le)
    exact_mod_cast (show (6:ℝ) * (R\S).card ≤ n by linarith)
  have cs := Finset.card_sdiff_add_card_eq_card sr
  omega

private lemma quadratic (G : SimpleGraph V) : G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
  have h := G.sum_degrees_eq_twice_card_edges
  have hb : (∑ v, G.degree v) ≤ Fintype.card V * Fintype.card V := by
    simpa using (sum_le_sum (s := (univ : Finset V)) (fun v _ => (G.degree_lt_card_verts v).le))
  rw [pow_two]; omega

private lemma patch_all {C N₀ : ℕ} (hyp : Patch.{u} C N₀) {U : Type u}
    [Fintype U] [DecidableEq U] (H : SimpleGraph U) (S : Finset U) (hs : Fintype.card U ≤ 8*S.card)
    (hd : ∀v∈S, Fintype.card U^999 ≤ H.degree v^1000) :
    ∃ A ⊆ S, S.card ≤ 2^17*A.card ∧ ∃ K ≤ H, Good K ((C+N₀+1)*Fintype.card U) ∧
      (∀v∈A,∀u,H.Adj v u → K.Adj v u) := by
  classical
  by_cases en : N₀ ≤ Fintype.card U
  · obtain ⟨A,as,sc,K,kh,g,rest⟩ := hyp H S en hs hd
    exact ⟨A,as,sc,K,kh,g.mono (by gcongr; omega),rest⟩
  · refine ⟨S, Finset.Subset.rfl, by omega, H, le_rfl, (singleton_pieces H).mono ?_,fun _ _ _ h => h⟩
    grw [quadratic H]; rw [sq]; gcongr; omega

private lemma deg_nc {W : Type*} (H : SimpleGraph W) (v : W) [Fintype (H.neighborSet v)] :
    H.degree v = Nat.card (H.neighborSet v) := by rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

private lemma patch_lift {C N₀ : ℕ} (hyp : Patch.{u} C N₀) (T S : Finset V)
    (st : S ⊆ T) (hrad : T.card ≤ 8*S.card)
    (hd : ∀ v ∈ S, T.card^999 ≤ G.degree v^1000) (hN : ∀ v∈S,∀ w,G.Adj v w→w∈T) :
    ∃ A ⊆ S, S.card ≤ 2^17 * A.card ∧ ∃ K ≤ G, Good K ((C+N₀+1) * T.card) ∧
      (∀v∈A,∀u,G.Adj v u→ K.Adj v u) := by
  classical
  let H : SimpleGraph T := G.induce (T : Set V)
  let s' : Finset T := S.subtype (· ∈ T)
  have card_s : s'.card = S.card := by
    simp only [s',Finset.card_subtype,Finset.filter_eq_self.mpr (fun a ha => st ha)]
  have mem_s {v : T} : v ∈ s' ↔ v.val ∈ S := by simp [s']
  have deq (v : T) (hv : v ∈ s') : H.degree v = G.degree v := by
    have hnbr : G.neighborSet v ⊆ (T:Set V) := fun w hw => hN v (mem_s.mp hv) w hw
    simpa only [H, deg_nc] using degree_induce_of_neighborSet_subset (G:=G) (s:=(T:Set V)) (v:=v) hnbr
  obtain ⟨A,ha,hsc,K,hk,gk,sat⟩ := patch_all (U:=T) hyp H s' (by simpa [card_s] using hrad) (fun v hv => by
    have h' := deq v hv
    simp only [deg_nc] at h' ⊢
    rw [h', Fintype.card_coe]; simpa only [deg_nc] using hd v (mem_s.mp hv))
  let i : T ↪ V := Function.Embedding.subtype _
  have kG : K.map i ≤ G := by
    intro a b h
    obtain ⟨x,y,kxy,rfl,rfl⟩ := (map_adj i K a b).mp h
    exact hk kxy
  refine ⟨A.map i, ?_, ?_, K.map i, kG, ?_, ?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    exact mem_s.mp (ha hx)
  · simpa only [card_map, card_s] using hsc
  · simpa only [Fintype.card_coe] using gk.map i
  · intro a ha' b gab
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ha'
    have hb : b ∈ T := hN u (mem_s.mp (ha hu)) b gab
    exact (map_adj i K _ _).mpr ⟨u,⟨b,hb⟩,sat _ hu _ gab,rfl,rfl⟩

private lemma gain {A : Finset V} (hFG : F ≤ G) (hd : ∀ v∈A, (G \ F).degree v < G.degree v) :
    ∑ v ∈ A, w (G.degree v) ≤ P G - P (G \ F) := by
  calc _ ≤ ∑ v ∈ A, (p (G.degree v) - p ((G \ F).degree v)) := sum_le_sum (fun v hv => p_step (hd v hv))
    _ ≤ _ := by simpa only [deg_nc] using cost_lower (show G \ F ≤ G from sdiff_le) A

private lemma edge_step {v u : V} (adj : G.Adj v u) : ∃ E ≤ G, Good E 1 ∧ E.Adj v u := by
  classical
  let E := (G.subgraphOfAdj adj).spanningCoe
  refine ⟨E,(G.subgraphOfAdj adj).spanningCoe_le, ?_, ?_⟩
  · have card : E.edgeFinset = {s(v,u)} := by
      ext x; rw [mem_edgeFinset,Subgraph.edgeSet_spanningCoe,edgeSet_subgraphOfAdj]; simp
    apply (singleton_pieces E).mono
    simp [card]
  · exact show s(v,u) = s(v,u) from rfl

private lemma amort {C N₀ B : ℕ} (hyp : Patch.{u} C N₀) (b₁ : 6 ≤ B) (b₂ : (C+N₀+1)*8*2^17 ≤ B)
    (G : SimpleGraph V) : ∃ m : ℕ, Good G m ∧ (m : ℝ) ≤ B * P G := by
  classical
  induction G using (wellFounded_lt (α := SimpleGraph V)).induction with
  | h G ih =>
    by_cases empty : G = ⊥
    · subst G; exact ⟨0, by simpa using singleton_pieces (⊥ : SimpleGraph V), by
        rw [Nat.cast_zero]; apply mul_nonneg (Nat.cast_nonneg B); exact sum_nonneg fun v _ => pnn _⟩
    have step (K : SimpleGraph V) (hKG : K ≤ G) (k : ℕ) (kp : 0 < k) (gk : Good K k)
        (credit : (k : ℝ) ≤ B * (P G - P (G \ K))) : ∃ m : ℕ, Good G m ∧ (m:ℝ) ≤ B * P G := by
      have lt : G \ K < G := lt_of_le_of_ne sdiff_le (fun eq => by
        simp [eq] at credit; omega)
      obtain ⟨m,hm,hm'⟩ := ih (G \ K) lt
      refine ⟨m+k, Good.of_le hKG gk hm, ?_⟩
      push_cast; linarith
    by_cases leaf : ∃ v : V, G.degree v = 1
    · obtain ⟨v,dv⟩ := leaf
      obtain ⟨u,adj⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
      obtain ⟨E,leE,gE,e⟩ := edge_step adj
      apply step E leE 1 (by decide) gE
      have gx := gain (A:={v}) leE (fun a ha => by
        obtain rfl := Finset.mem_singleton.mp ha; exact degree_drop leE e)
      simp [dv,w] at gx
      apply le_trans _ (mul_le_mul_of_nonneg_left gx (Nat.cast_nonneg B)); norm_num; omega
    obtain ⟨z,c,R,hc,hr,sub,nt⟩ := Posa.exists_cycle_small_neighborhood_pos G empty
      (fun v pos => by have h : G.degree v ≠ 1 := fun e => leaf ⟨v,e⟩; omega)
    let T := R ∪ R.biUnion (fun v => G.neighborFinset v)
    have rt : R ⊆ T := subset_union_left
    have npos : 0 < T.card := Finset.card_pos.mpr (hr.mono rt)
    have drop (v) (hv : v ∈ R) := drop_cycle hc v (List.mem_toFinset.mp (sub hv))
    by_cases heavy : (1/6 : ℝ) ≤ ∑ v∈R, w (G.degree v)
    · apply step c.toSubgraph.spanningCoe c.toSubgraph.spanningCoe_le 1 (by decide) (good_of_cycle hc)
      have g := gain c.toSubgraph.spanningCoe_le (A:=R) (by intro v hv; simpa only [deg_nc] using drop v hv)
      have hb : (6:ℝ) ≤ B := by exact_mod_cast b₁
      norm_num only [Nat.cast_one]
      calc (1:ℝ) = 6*(1/6) := by norm_num
        _ ≤ _ := mul_le_mul hb (heavy.trans g) (by norm_num) (by positivity)
    · have act (v) (hv : v∈R) : 0 < G.degree v := lt_of_le_of_lt (Nat.zero_le _) (drop v hv)
      obtain ⟨S,sr,sc,hd⟩ := high_set R act T.card npos nt (lt_of_not_ge heavy)
      have nT (v) (hv : v ∈ S) (w : V) (ha : G.Adj v w) : w ∈ T :=
        mem_union_right _ (mem_biUnion.mpr ⟨v,sr hv,(G.mem_neighborFinset v w).mpr ha⟩)
      obtain ⟨A,as,ac,K,kg,gk,sat⟩ := patch_lift hyp T S (sr.trans rt) sc hd nT
      apply step K kg ((C+N₀+1)*T.card) (by positivity) gk
      have gc := retire_cost (show G \ K ≤ G from sdiff_le) A (fun v hv => act v (sr (as hv)))
        (fun v hv u hu => hu.2 (sat v hv u hu.1))
      have bound : (C+N₀+1)*T.card ≤ B*A.card := calc
        _ ≤ (C+N₀+1) * (8*(2^17*A.card)) := Nat.mul_le_mul_left _ (sc.trans (Nat.mul_le_mul_left _ ac))
        _ = ((C+N₀+1)*8*2^17)*A.card := by ac_rfl
        _ ≤ _ := by gcongr
      exact (show (((C+N₀+1)*T.card : ℕ) : ℝ) ≤ (B:ℝ)*A.card by exact_mod_cast bound).trans
        (mul_le_mul_of_nonneg_left gc (by positivity))

theorem from_patch (Pch : ∃ C N₀ : ℕ, Patch.{u} C N₀) : ∃ f : ℕ → ℝ,
    (f =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) ∧
    ∀ {U : Type u} [Fintype U] [DecidableEq U] (H : SimpleGraph U), ∃ D : Finset H.Subgraph,
      (∀ X ∈ D, Reduction.Piece X.coe) ∧ IsDecomposition H D ∧ (D.card : ℝ) ≤ f (Fintype.card U) := by
  obtain ⟨C,N₀,h⟩ := Pch
  let B := 6 + (C+N₀+1)*8*2^17
  let L : ℝ := B * ∑' i, w i
  refine ⟨fun n => L*(n:ℝ), (Asymptotics.isBigO_refl _ _).const_mul_left _, ?_⟩
  intro U _ _ H
  obtain ⟨m,gm,hm⟩ := amort (B:=B) h (by dsimp [B]; omega) (by dsimp [B]; omega) H
  obtain ⟨D,hd,dc,mc⟩ := gm
  refine ⟨D,hd,dc,(show (D.card:ℝ) ≤ m by exact_mod_cast mc).trans (hm.trans ?_)⟩
  simpa [L, mul_assoc] using mul_le_mul_of_nonneg_left (Punif H) (Nat.cast_nonneg B)

end Erdos184.Outer
