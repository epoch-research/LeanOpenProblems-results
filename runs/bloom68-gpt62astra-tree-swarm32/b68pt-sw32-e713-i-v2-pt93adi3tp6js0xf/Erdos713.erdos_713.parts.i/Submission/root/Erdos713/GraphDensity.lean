import Submission.Erdos713.CleanInterface

/-! Eventual graph-level uniform positive density of private paths. -/
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
namespace E713.Fine
open RunKernel PPath Finset
noncomputable section
universe v w
variable {V : Type v} {W : Type w} [Fintype V] [Nonempty V] [Fintype W] [DecidableEq V] [DecidableEq W]

abbrev CleanLaw (V : Type*) (W : Type*) [Fintype V] [DecidableEq V] [DecidableEq W] :=
  ∀ (k:ℕ) (S:Mat V) (P:GateK V) (pin:V→V→Finset W) (near:W→Finset V) (B J:ℕ) (emit touch out s I p:ℝ),
    HasClean k S P pin near B J emit touch out s I p

theorem mean_of_graph (law:CleanLaw V W) (ι:V↪W) (D:SimpleGraph V) (G:SimpleGraph W) (sub:D ≤ G.comap ι)
    {s h B K q k:ℕ} (pin:V→V→Finset W)
    (width:∀ x u,(pin x u).card≤2*q) (loc:∀ x u w,w∈pin x u→G.Adj (ι x) w ∨ G.Adj (ι u) w) (hf:LinkFree G s) (hh:2*s+2≤h) (hc:∀w,1+s*G.degree w/h≤B)
    {Δ p:ℝ} (hΔ:0<Δ) (dmax:∀x,(D.degree x:ℝ)≤Δ)
    (weightMean:p≤total (mass (P D K Δ pin (nearSupport ι G h))^k * A D Δ)/Fintype.card V) :
    p-graphPenalty k q B K h Δ ≤ (∑x,∑y,densityAt D K Δ pin (nearSupport ι G h) k x y)/Fintype.card V := by
  let S := A D Δ; let near := nearSupport ι G h
  have hS : Bi S := by convert Wedge.adj_bi D dmax hΔ using 1; ext x y; rfl
  have hn : (0:ℝ)<Fintype.card V := by positivity
  have hs (x y:V) : S x y ≤ 1/Δ := by simpa [S,A,Wedge.adjM] using Wedge.adjM_bound D hΔ.le x y
  have hnear := (near_bounds ι G hf hh hc).1
  have hi := initial_aggregate D K Δ pin near k width hnear (by positivity : 0≤1/Δ) hS hs
  have hinit : (∑a,∑b,event (wfun D K Δ pin near k a b) (fun r=>contam pin near r a))/Fintype.card V ≤ _ :=
    (div_le_iff₀ hn).mpr (by rw [mul_comm]; exact hi)
  apply law k S (P D K Δ pin near) pin near (2*(2*q)) B ((1+3*(K:ℝ))*(1/Δ)) ((2*(K:ℝ))*(h/Δ+((h:ℝ)+B)/Δ))
      (1/Δ) (1/Δ) (k*(2*(K:ℝ)*(2*q:ℕ)*B*(1/Δ))) p (by positivity) (by positivity) (by positivity) (by positivity)
      (Wedge.strongRecord_nonneg D K Δ pin near) (sw_row D K Δ pin near hS) hS.nn hS.rows hs
      (prefix_width pin width) hnear (slot_inj D K Δ pin near) (prefix_core D K Δ pin near hS hs)
      _ (prefix_out D K Δ pin near hS hs) hinit weightMean
  intro a w hw; apply prefix_mark D K Δ pin near hS (fun w z=>G.Adj (ι z) w) loc _ _ a w hw
  · intro w a; exact long_push ι G D sub hΔ hS h hnear w le_rfl a
  · intro w a; exact off_near ι G D sub hΔ.le h a w

/- Rewrite the fixed graph penalty to its native and vanishing parts. -/
def pen0 (k q B K:ℕ) : ℝ :=
  4*k*(1+4*(k:ℝ))*(1+3*K) + (k:ℝ)^2*(4*q)*(2*K+1)*B + (4*k+1+k*(4*q)*B) + 4*k*K*q*B

def pen1 (k q K:ℕ) : ℝ := 16*(k:ℝ)^2*q*K

lemma pen_eq (k q B K h:ℕ) (Δ:ℝ) : graphPenalty k q B K h Δ = pen0 k q B K/Δ + pen1 k q K*(h/Δ) := by
  unfold graphPenalty prefixPenalty pen0 pen1; push_cast; ring

lemma penalty_scales (k q K:ℕ) {d c : ℝ} (hd : 0<d) (hc : 0<c) :
    ∃η : ℝ, 0<η ∧ ∀θ : ℝ, 0<θ → θ≤η → ∀B:ℕ, ∃N:ℕ, 0<N ∧ ∀n:ℕ,N≤n → ∀Δ:ℝ,c*Real.sqrt n ≤ Δ →
      graphPenalty k q B K ⌈θ*Δ⌉₊ Δ ≤ d := by
  have hp : 0≤pen1 k q K := by unfold pen1; positivity
  let η := d/(4*(1+pen1 k q K))
  have he : 0<η := by dsimp [η]; positivity
  have he' : pen1 k q K * η ≤ d/4 := by
    have e : (1+pen1 k q K)*η = d/4 := by dsimp [η]; field_simp
    linarith only [he,e]
  refine ⟨η,he,?_⟩; intro θ ht hθ B
  let t := (1 + pen0 k q B K + pen1 k q K)/(d/2)
  have h₀ : 0≤pen0 k q B K := by unfold pen0; positivity
  have htp : 0 < t := by dsimp [t]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((t/c)^2)
  have hn₀ : 0<N := by exact_mod_cast (show (0:ℝ)<N from (sq_nonneg _).trans_lt hN)
  refine ⟨N,hn₀,?_⟩; intro n hn Δ hscale
  have hb : t ≤ Δ := by
    have hsq := hN.le.trans (show (N:ℝ)≤n by exact_mod_cast hn)
    rw [←Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ)≤_)] at hsq
    exact ((div_le_iff₀ hc).mp (le_of_sq_le_sq hsq (Real.sqrt_nonneg _))).trans (by simpa [mul_comm] using hscale)
  have hΔ := htp.trans_le hb
  have hbound : (pen0 k q B K + pen1 k q K)/Δ ≤ d/2 := by
    apply (div_le_iff₀ hΔ).mpr
    have hh := (div_le_iff₀ (by positivity : 0<d/2)).mp hb
    linarith only [hh]
  have hceil : (⌈θ*Δ⌉₊:ℝ) ≤ θ*Δ+1 := (Nat.ceil_lt_add_one (mul_nonneg ht.le hΔ.le)).le
  rw [pen_eq]
  calc
    _ ≤ pen0 k q B K/Δ + pen1 k q K*((θ*Δ+1)/Δ) := by gcongr
    _ = (pen0 k q B K+pen1 k q K)/Δ + pen1 k q K*θ := by field_simp; ring
    _ ≤ d/2 + d/4 := add_le_add hbound ((mul_le_mul_of_nonneg_left hθ hp).trans he')
    _ ≤ _ := by linarith

/-- At every large blowup factor, the fractional cutoff may be arbitrarily small; the
cardinality needed in the support can then depend on that cutoff and the near-set bound. -/
theorem mean_at_scales (k : ℕ) {a c:ℝ} (ha : 0<a) (hc : 0<c) :
    ∃t₀:ℕ, 0<t₀ ∧ ∀t:ℕ,t₀≤t → ∀s K q:ℕ, ∃η:ℝ,0<η ∧ ∀θ:ℝ,0<θ→θ≤η→∀B:ℕ,∃N:ℕ,0<N ∧
      ∀(V:Type v) (W:Type w) [Fintype V] [Nonempty V] [Fintype W] [DecidableEq V] [DecidableEq W],
      CleanLaw V W → ∀(ι:V↪W)(D:SimpleGraph V)(G:SimpleGraph W),D≤G.comap ι → N≤Fintype.card V →
      ∀Δ:ℝ,c*Real.sqrt ((t:ℝ)*Fintype.card V)≤Δ → LinkFree G s → 4*s+1≤K →
      2*s+2≤⌈θ*Δ⌉₊ → (∀w,1+s*G.degree w/⌈θ*Δ⌉₊≤B) → (∀x,(D.degree x:ℝ)≤Δ) → (∀x,a*Δ≤D.degree x) →
      ∀pin:V→V→Finset W, (∀x u,(pin x u).card≤2*q) → (∀x u w,w∈pin x u→G.Adj (ι x) w ∨ G.Adj (ι u) w) → a^(2*k+1)/4 ≤ (∑x,∑y,densityAt D K Δ pin (nearSupport ι G ⌈θ*Δ⌉₊) k x y)/Fintype.card V := by
  obtain ⟨t₀,ht₀,H⟩ := Wedge.strong_endpoint_scales.{v,w} k ha hc
  refine ⟨t₀,ht₀,?_⟩; intro t ht s K q
  have hp : 0<a^(2*k+1)/4 := by positivity
  obtain ⟨η,hη,scl⟩ := penalty_scales k q K hp hc
  refine ⟨η,hη,?_⟩; intro θ hθ hθ' B
  obtain ⟨N,hN,hden⟩ := H t ht (4*s) K (2*q) B
  obtain ⟨M,hM,hs⟩ := scl θ hθ hθ' B
  refine ⟨max N M,lt_of_lt_of_le hN (le_max_left ..),?_⟩
  intro V W _ _ _ _ _ law ι D G sub hn Δ hscale hf hK hh hcap hmax hmin pin width loc
  let h := ⌈θ*Δ⌉₊
  have ht' : (1:ℝ)≤t := by exact_mod_cast (lt_of_lt_of_le ht₀ ht)
  have hn' : (0:ℝ)<Fintype.card V := by positivity
  have hstd : c*Real.sqrt (Fintype.card V)≤Δ := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hc.le) hscale
    simpa using mul_le_mul_of_nonneg_right ht' hn'.le
  have hΔ : 0<Δ := (by positivity : 0<c*Real.sqrt (Fintype.card V)).trans_le hstd
  have hd := hden V W D ((le_max_left ..).trans hn) Δ hscale (boundedCovers_of_linkFree D (linkFree_sub ι sub hf)) hK
    pin (nearSupport ι G h) width (near_bounds ι G hf hh hcap).1 hmax hmin
  have hpen := hs _ ((le_max_right ..).trans hn) Δ hstd
  have hm := mean_of_graph law ι D G sub pin width loc hf hh hcap hΔ hmax (k:=k) (K:=K) (p:=a^(2*k+1)/2) (by
    have heq : A D Δ = Wedge.adjM D Δ := by ext x y; rfl
    rw [heq]; exact hd)
  linarith only [hpen,hm]

end
end E713.Fine
