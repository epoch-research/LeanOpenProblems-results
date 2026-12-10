import Submission.Mixed29.Geometry

/-! Fixed-label limit dichotomy and diffuse-third alternative. -/
noncomputable section
namespace Erdos101.Mixed29
open Function Filter Finset
open scoped Topology
variable {V E : Type*} [Fintype V]

/-- The output (definitionally `PacketNet.BalancedAt` after unfolding `meets`). -/
def Balanced (S : Finset E) (pt : Fin 4 → E → V) (κ G : ℝ) (d : ℕ) : Prop :=
  ∃ A ⊆ S, A.Nonempty ∧ (Fintype.card V)^2 ≤ d*A.card ∧
    ∃ (p : V → Pt) (l : E → Pt) (D : E → ℝ), Set.InjOn l ↑A ∧
      (∀ e ∈ A, ∀ i, (p (pt i e)).2 = (l e).1 * (p (pt i e)).1 + (l e).2) ∧
      (∀ e ∈ A, 0 < D e) ∧
      (∀ e ∈ A, ∀ i j : Fin 3, dist (p (pt i.castSucc e)).1 (p (pt j.castSucc e)).1 ≤ D e) ∧
      (∀ e ∈ A, ∀ i j : Fin 3, i ≠ j → κ * D e ≤ dist (p (pt i.castSucc e)).1 (p (pt j.castSucc e)).1) ∧
      ∀ e ∈ A, G * D e ≤ dist (p (pt (Fin.last 3) e)).1 (p (pt 0 e)).1

private lemma bit_perm : ∀ a : Fin 4 → Bool, (∃ i j, a i ≠ a j) → ∃ ρ : Perm4,
    a (ρ 0) = a (ρ 1) ∧ a (ρ 0) ≠ a (ρ 3) := by decide

private lemma popular (S : Finset E) {A : Type*} [Nonempty A] [Fintype A] [DecidableEq A] (f : E → A) :
    ∃ a, S.card ≤ Fintype.card A * (S.filter fun e => f e = a).card := by
  classical
  let c := fun a => (S.filter fun e => f e = a).card
  obtain ⟨a,_,ha⟩ := (univ : Finset A).exists_max_image c univ_nonempty
  use a
  calc S.card = ∑ b : A, c b := by simp [c,sum_card_fiberwise_eq_card_filter]
       _ ≤ ∑ _b : A, c a := sum_le_sum fun b => ha b
       _ = _ := by simp [c]

/-- The cardinality, distinctness and incidence information that survives in
    the nonlimiting (honest) drawings of a fixed finite template. -/
structure Draws (S : Finset E) (pt : Fin 4 → E → V) where
  p : ℕ → V → Pt
  l : ℕ → E → Pt
  xlim : V → ℂ
  tend : ∀ i, Tendsto (fun n => (p n i).1) atTop (𝓝 (xlim i))
  l_inj : ∀ n, Set.InjOn (l n) ↑S
  meets : ∀ n e, e ∈ S → ∀ i, (p n (pt i e)).2 = (l n e).1 * (p n (pt i e)).1 + (l n e).2
  x_inj : ∀ n e, e ∈ S → Injective (fun i => (p n (pt i e)).1)

variable {S : Finset E} {pt : Fin 4 → E → V}

private lemma prune_tight {C H n : ℕ} 
    (S : Finset E) (hS : n ≤ H*S.card) (Bad : Perm4 → E → Prop)
    [DecidableRel Bad] (hb : ∀ σ, C * (S.filter (Bad σ)).card ≤ n)
    (hcost : 2*24*H ≤ C) :
    ∃ G ⊆ S, n ≤ 2*H*G.card ∧ ∀ e ∈ G, ∀ σ, ¬Bad σ e := by
  classical
  let B := univ.biUnion fun σ => S.filter (Bad σ)
  have hB : B ⊆ S := biUnion_subset.mpr fun σ _ => filter_subset _ _
  have eqn : Fintype.card Perm4 = 24 := by rw [Fintype.card_perm, Fintype.card_fin]; decide
  have hug : 2*24*H*B.card ≤ 24*n := calc
    _ ≤ C*B.card := Nat.mul_le_mul_right _ hcost
    _ ≤ C*(∑ σ, (S.filter (Bad σ)).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ (∑ _ : Perm4, n) := by rw [mul_sum]; exact sum_le_sum fun σ _ => hb σ
    _ = _ := by simp [eqn]
  have hug' : 2*H*B.card ≤ n := by nlinarith only [hug]
  refine ⟨S\B, sdiff_subset, ?_, ?_⟩
  · have hh := card_sdiff_add_card_eq_card hB
    have hhh := congrArg (H*·) hh
    simp only [Nat.mul_add] at hhh
    nlinarith only [hS,hhh,hug']
  · intro e he σ hs
    have ⟨hS,h⟩ := mem_sdiff.mp he
    exact h (mem_biUnion.mpr ⟨σ,mem_univ _,mem_filter.mpr ⟨hS,hs⟩⟩)

set_option maxHeartbeats 2000000 in
/-- If the limiting abscissas on every marked quartet have exactly two classes,
    both distinguished by a fixed binary mask, a tight-pair upper bound leaves
    one slot order with balanced near triangles and arbitrarily large far separation.
    The slot order is fixed *before* choosing `G`. No count of possible drawings,
    limits, masks or asymptotic scales enters the density cost. -/
theorem split (A : Draws S pt) (hit : V → Bool)
    (hmix : ∀ e ∈ S, ∃ i j, hit (pt i e) ≠ hit (pt j e))
    (lim : ∀ e ∈ S, ∀ i j, A.xlim (pt i e) = A.xlim (pt j e) ↔ hit (pt i e) = hit (pt j e))
    (H : ℕ) (_hH : 0 < H) (hsize : 0 < Fintype.card V) (hd : (Fintype.card V)^2 ≤ H*S.card)
    (τ : ℝ) (hτ : 0 < τ)
    (tiny : ∀ n (ρ : Perm4) (T : Finset E), T ⊆ S →
      (∀ e ∈ T, Tight τ (fun i => (A.p n (pt (ρ i) e)).1)) →
      (2*24*48*H)*T.card ≤ (Fintype.card V)^2) :
    ∃ σ : Perm4, ∀ G : ℝ, 0 < G → Balanced S (fun i => pt (σ i)) (min τ 1 / 4) G (96*H) := by
  classical
  obtain ⟨ρ,hρ⟩ : ∃ f : E → Perm4, ∀ e ∈ S, hit (pt (f e 0) e) = hit (pt (f e 1) e) ∧
      hit (pt (f e 0) e) ≠ hit (pt (f e 3) e) := by
    choose g hg using fun e he => bit_perm (fun i => hit (pt i e)) (hmix e he)
    exact ⟨fun e => if he : e ∈ S then g e he else 1,fun e he => by simpa [he] using hg e he⟩
  let key (e : E) : Perm4 × Bool := (ρ e, decide (hit (pt (ρ e 2) e) = hit (pt (ρ e 0) e)))
  obtain ⟨⟨σ,b⟩,hs⟩ := popular S key
  let T := S.filter (fun e => key e = (σ,b))
  have hT : T ⊆ S := filter_subset _ _
  have eqn : Fintype.card (Perm4 × Bool) = 48 := by rw [Fintype.card_prod, Fintype.card_bool,Fintype.card_perm,Fintype.card_fin]; decide
  have hret : (Fintype.card V)^2 ≤ (48*H)*T.card := calc
    _ ≤ H*S.card := hd
    _ ≤ H*(48*T.card) := Nat.mul_le_mul_left H (by rwa [eqn] at hs)
    _ = _ := by ring
  let p (e : E) (i : Fin 4) := pt (σ i) e
  have hfib (e : E) (he : e ∈ T) : ρ e = σ ∧ decide (hit (p e 2) = hit (p e 0)) = b := by
    have hh := (Prod.mk.inj <| (mem_filter.mp he).2)
    exact ⟨hh.1,by simpa [p,hh.1] using hh.2⟩
  have hlim (e : E) (he : e ∈ T) : A.xlim (p e 0) = A.xlim (p e 1) ∧ A.xlim (p e 0) ≠ A.xlim (p e 3) := by
    obtain ⟨h1,h2⟩ := hρ e (hT he)
    rw [(hfib e he).1] at h1 h2
    exact ⟨(lim e (hT he) _ _).2 h1, mt (lim e (hT he) _ _).1 h2⟩
  let x (n : ℕ) (e : E) (i : Fin 4) := (A.p n (p e i)).1
  have ht (e : E) (i j : Fin 4) : Tendsto (fun n => dist (x n e i) (x n e j)) atTop
      (𝓝 (dist (A.xlim (p e i)) (A.xlim (p e j)))) := (A.tend _).dist (A.tend _)
  cases b with
  | false =>
    exfalso
    have ha : ∀ᶠ n in atTop, ∀ e ∈ T, Tight τ (x n e) := by
      apply T.eventually_all.mpr
      intro e he
      obtain ⟨c01,n03⟩ := hlim e he
      have n20 : hit (p e 2) ≠ hit (p e 0) := of_decide_eq_false (hfib e he).2
      have n02 : A.xlim (p e 0) ≠ A.xlim (p e 2) := mt (lim e (hT he) _ _).1 n20.symm
      have a2 := (ht e 0 1).eventually_lt (tendsto_const_nhds.mul (ht e 0 2))
        (show dist (A.xlim (p e 0)) (A.xlim (p e 1)) < τ * dist (A.xlim (p e 0)) (A.xlim (p e 2)) by rw [c01,dist_self]; exact mul_pos hτ (dist_pos.mpr (c01 ▸ n02)))
      have a3 := (ht e 0 1).eventually_lt (tendsto_const_nhds.mul (ht e 0 3))
        (show dist (A.xlim (p e 0)) (A.xlim (p e 1)) < τ * dist (A.xlim (p e 0)) (A.xlim (p e 3)) by rw [c01,dist_self]; exact mul_pos hτ (dist_pos.mpr (c01 ▸ n03)))
      filter_upwards [a2,a3] with n h2 h3 using ⟨h2.le,h3.le⟩
    obtain ⟨n,hn⟩ := ha.exists
    have hh := tiny n σ T hT hn
    have : 0 < (Fintype.card V)^2 := pow_pos hsize _
    nlinarith only [hh,hret,this]
  | true =>
    refine ⟨σ,fun G hG => ?_⟩
    have large : ∀ᶠ n in atTop, ∀ e ∈ T, max G 2 * D3 (x n e) ≤ dist (x n e 0) (x n e 3) := by
      apply T.eventually_all.mpr
      intro e he
      obtain ⟨c01,n03⟩ := hlim e he
      have c20 : A.xlim (p e 2) = A.xlim (p e 0) := (lim e (hT he) _ _).2 (of_decide_eq_true (hfib e he).2)
      have td : Tendsto (fun n => D3 (x n e)) atTop (𝓝 0) := by
        simpa [D3,←c01,c20] using (((ht e 0 1).add (ht e 0 2)).add (ht e 1 2))
      exact ((tendsto_const_nhds.mul td).eventually_lt (ht e 0 3)
        (show max G 2 * 0 < dist _ _ by rw [mul_zero]; exact dist_pos.mpr n03)).mono fun _ hh => hh.le
    obtain ⟨n,hn⟩ := large.exists
    let Bad (ρ : Perm4) (e : E) := Tight τ (x n e ∘ ρ)
    have hb (ρ : Perm4) : (2*24*48*H)*(T.filter (Bad ρ)).card ≤ (Fintype.card V)^2 :=
      tiny n (ρ.trans σ) _ (Subset.trans (filter_subset _ _) hT) fun e he => (mem_filter.mp he).2
    obtain ⟨Q,hQ,hQcard,hQt⟩ := prune_tight
      T hret Bad hb (by omega)
    have hQcard' : (Fintype.card V)^2 ≤ 96*H*Q.card := by simpa [Nat.mul_assoc, ← Nat.mul_assoc] using hQcard
    have hQne : Q.Nonempty := by
      by_contra! hem
      simp [hem] at hQcard'; omega
    have dpos (e) (he : e ∈ Q) : 0 < D3 (x n e) := by
      have hinj : Injective (x n e) := (A.x_inj n e (hT (hQ he))).comp σ.injective
      have hdist := dist_pos.mpr (hinj.ne (by decide : (0:Fin 4) ≠ 1))
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hdist dist_nonneg) dist_nonneg
    refine ⟨Q,Subset.trans hQ hT,hQne,hQcard',A.p n,A.l n,fun e => D3 (x n e),
      (A.l_inj n).mono (by exact_mod_cast Subset.trans hQ hT),fun e he i => A.meets n e (hT (hQ he)) _,
      dpos,fun e _ => dist_le_D3 (x n e),fun e he => ?_,fun e he => ?_⟩
    · exact balanced_of_no_tight hτ (le_trans (mul_le_mul_of_nonneg_right (le_max_right G 2) (dpos e he).le) (hn e (hQ he))) (hQt e he)
    · exact (le_trans (mul_le_mul_of_nonneg_right (le_max_left G 2) (dpos e he).le) (hn e (hQ he))).trans_eq (dist_comm _ _)

end Erdos101.Mixed29
#print axioms Erdos101.Mixed29.split
