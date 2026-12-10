import Submission.Erdos713.PrefixPorts
import Submission.Erdos713.LabelSizes
import Submission.Erdos713.TraceAverages

/-! The entries consumed by the ambient-weight role selector with compiled graph hypotheses. -/
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
namespace E713.Fine
open RunKernel PPath Finset
variable {V W : Type*} [Fintype V] [Nonempty V] [DecidableEq V] [DecidableEq W]
noncomputable section

def atomCore (k K : ℕ) (C σ: ℝ) := k*C*((1+3*(K:ℝ))*σ+σ)
def atomMark (k K : ℕ) (C ρ τ : ℝ) := k*C*((2*(K:ℝ))*(max τ ρ+ρ))

structure RouteEst (k : ℕ) (raw:V→V→Trace k V→ℝ) (pin:V→V→Finset W) (near:W→Finset V) (u v J:ℕ) (C c m:ℝ) : Prop where
  nn : ∀a b r,0≤raw a b r
  total : ∀a b,(∑r,raw a b r) ≤ C/Fintype.card V
  sizeC : ∀a b r,0<raw a b r→(coreSet r).card≤u
  sizeM : ∀a b r,0<raw a b r→(markSet pin r).card≤v
  nearSize : ∀w,(near w).card≤J
  hitC : ∀a b z,event (raw a b) (fun r=>z∈coreSet r) ≤ c/Fintype.card V
  hitM : ∀a b w,a∉near w→b∉near w→event (raw a b) (fun r=>w∈markSet pin r) ≤ m/Fintype.card V

lemma exp_pair (f:V→V→ℝ) : (𝔼 x,𝔼 y,Fintype.card V*f x y)=(∑x,∑y,f x y)/Fintype.card V := by
  rw [scaled_average (fun y x=>f x y), sum_comm]

/-- Graph-level single-mark bounds in the exact coverage-sum normalization needed by `route_good`. -/
theorem estimates (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V)
    {ℓ J k:ℕ} {C σ τ ρ:ℝ} (hk:5≤k) (hC:0≤C)(hσ:0≤σ) (hS:Bi (A D Δ))
    (cap : ∀L:ℕ,4 ≤ L → ∀x y,(A D Δ^L) x y≤C/Fintype.card V)
    (pmax : ∀L:ℕ,1 ≤ L → ∀x y,(A D Δ^L) x y≤σ)
    (hpin:∀x u,(pin x u).card≤ℓ) (hnear:∀w,(near w).card≤J)
    (N:W→V→Prop) (hp:∀x u w,w∈pin x u→N w x ∨ N w u)
    (two : ∀w,∀m:ℕ,2 ≤ m → ∀a,push (A D Δ^m) (fun z=>PortLight.mark (N w z)) a≤ρ)
    (one : ∀w a,a∉near w→push (A D Δ) (fun z=>PortLight.mark (N w z)) a≤τ) :
    RouteEst k (wfun D K Δ pin near k) pin near (4*k) (k*(2*ℓ)) J C (atomCore k K C σ) (atomMark k K C ρ τ) := by
  let S := A D Δ; let P₀ := P D K Δ pin near
  have qH : 0≤C/(Fintype.card V:ℝ) := div_nonneg hC (Nat.cast_nonneg _)
  refine ⟨fun x y=>wfun_nonneg D K Δ pin near x y hS,fun x y=>?_,fun _ _ r _=>card_coreSet r,
      fun _ _ r _=>card_markSet r pin hpin,hnear,?_,?_⟩
  · rw [weight_total]
    exact (cell_chain_dom (fun u v=>Wedge.mass_strong_nonneg D K Δ pin near u v) hS (mass_dom D K Δ pin near) k x y).trans
      (cap _ (by omega) _ _)
  · intro a b z
    let g (j:Fin k) (r:Trace k V):=coreHit z (r j).1 (r j).2
    have hw := wfun_nonneg (k:=k) D K Δ pin near a b hS
    refine (event_mono hw (B:=fun r=>∃j∈(univ:Finset (Fin k)),g j r) ?_).trans ((event_biUnion hw univ g).trans ?_)
    · intro r hh; obtain ⟨⟨j,c⟩,_,rfl⟩ := mem_image.mp hh
      exact ⟨j,mem_univ _,locals_hit j c⟩
    · calc
        _ ≤ ∑_j:Fin k,C/(Fintype.card V:ℝ)*((1+3*(K:ℝ))*σ+σ) := sum_le_sum fun j _=>
          core_cost D K Δ pin near σ _ hk hS qH hσ cap pmax z j a b
        _ = _ := by simp [atomCore]; ring
  · intro a b w ha hb
    let g (j:Fin k) (r:Trace k V):= w∈marked pin (r j).2
    have hw := wfun_nonneg (k:=k) D K Δ pin near a b hS
    refine (event_mono hw (B:=fun r=>∃j∈(univ:Finset (Fin k)),g j r) ?_).trans ((event_biUnion hw univ g).trans ?_)
    · intro r hh; obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hh; exact ⟨j,hj,hj'⟩
    · calc
        _ ≤ ∑_j:Fin k,C/(Fintype.card V:ℝ)*((2*(K:ℝ))*(max τ ρ+ρ)) := sum_le_sum fun j _=>
          mark_cost D K Δ pin near ρ _ τ hk hS qH cap w (N w) (fun x u=>hp x u w) (two w) j a b (one w a ha) (one w b hb)
        _ = _ := by simp [atomMark]; ring

/-- Arrow-by-arrow inputs to `RoleSelect.route_good`, in the normalization used there. -/
theorem estimates_of_graph [Fintype W] (ι:V↪W) (D:SimpleGraph V) (G:SimpleGraph W)
    (sub:D≤G.comap ι) {s h B K q k:ℕ} (hk:5≤k) (pin:V→V→Finset W)
    (width:∀x u,(pin x u).card≤2*q) (loc:∀x u w,w∈pin x u→G.Adj (ι x) w ∨ G.Adj (ι u) w) (hf:LinkFree G s) (hh:2*s+2≤h)
    (hc:∀w,1+s*G.degree w/h≤B) {Δ C:ℝ} (hΔ:0<Δ) (hC:0≤C) (dmax:∀x,(D.degree x:ℝ)≤Δ)
    (cap:∀L:ℕ,4≤L→∀x y,(A D Δ^L) x y ≤C/Fintype.card V) :
    let near := nearSupport ι G h; let raw := wfun D K Δ pin near k
    RouteEst k raw pin near (4*k) (k*(2*(2*q))) B C (atomCore k K C (1/Δ))
        (atomMark k K C (((h:ℝ)+B)/Δ) (h/Δ)) := by
  let S := A D Δ; let near := nearSupport ι G h
  have hS : Bi (A D Δ) := by convert Wedge.adj_bi D dmax hΔ using 1; ext x y; rfl
  have hp (x y : V) : S x y ≤ 1/Δ := by simpa only [S,A,Wedge.adjM,Matrix.of_apply] using Wedge.adjM_bound D hΔ.le x y
  have hσ : 0 ≤ 1/Δ := by positivity
  have hN := near_bounds ι G hf hh hc
  exact estimates D K Δ pin near hk hC hσ hS cap (fun L hL=>powers_at_most hS hσ hp hL) width hN.1
      (fun w x=>G.Adj (ι x) w) loc (fun w m hm x=>long_push ι G D sub hΔ hS h hN.1 w hm x)
      (fun w x=>off_near ι G D sub hΔ.le h x w)

end
end E713.Fine
