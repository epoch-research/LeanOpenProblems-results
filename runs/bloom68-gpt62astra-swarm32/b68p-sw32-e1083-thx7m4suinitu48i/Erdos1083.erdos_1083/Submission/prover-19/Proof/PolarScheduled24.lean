import Submission.Proof.PolarPacket24

/-! # Construction of the scheduled two-ended cut

The second zero sets are native blue polynomials, one per red sign. Their edge
masks are disjoint, so their entire budget is covered by a **single** same-scale
blue wall, the product of these polynomials. Its degree may be large but is
chosen before the instance. No smallness of wall populations is assumed.
-/
namespace Polar24.Endpoint
open Actual Polar24.Graph Finset Filter MvPolynomial
open scoped Classical
noncomputable section
universe u

/-- Combine all the blue wall equations without counting a selected edge twice. -/
private theorem merge_blue {A B L : Type u} {h j t t' : ℕ} (I : Instance A B L) (p : A → Pt h)
    (q : B → Pt j) (F : Fin t → Poly h) (F' : Signs t → Fin t' → Poly j) (K : Finset (Signs t)) :
    (∑ i ∈ K, (wallSet ((geometry (pass I p F) q F').second i)).card) ≤
      (wall I.E I.dst q (∏ i,∏ l, F' i l)).card := by
  let P := pass I p F
  let Kwall (i : Signs t) := wallSet ((geometry P q F').second i)
  have hd : (K : Set _).PairwiseDisjoint Kwall := by
    intro i _ j _ hij
    exact Disjoint.mono (wallSet_subset _) (wallSet_subset _) (edgeSet_disjoint P hij)
  change ∑ i ∈ K, (Kwall i).card ≤ _
  rw [← card_biUnion hd]
  apply card_le_card
  intro e he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  obtain ⟨⟨he',_⟩,hz⟩ := (mem_second_wall I p q F F' i e).mp hi
  refine mem_filter.mpr ⟨he',?_⟩
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) hz

private theorem pack_at {A B L : Type u} {h j u₁ u₂ D₁ D₂ cx cy a b R kid H : ℕ} {Cx Cy ε η : ℝ}
    (I : Instance A B L) (p : A → Pt h) (q : B → Pt j)
    (F : Fin (h*u₁) → Poly h) (F' : Signs (h*u₁) → Fin (j*u₂) → Poly j)
    (hn : (∏ t, F t) ≠ 0) (hd : (∏ t,F t).totalDegree ≤ 2*h^2*D₁)
    (hn' : ∀ i, (∏ t, F' i t) ≠ 0 ∧ (∏ t,F' i t).totalDegree ≤ 2*j^2*D₂)
    {Rmin : ℕ} (Plan0 : Plan (geometry (pass I p F) q F') D₁ D₂ h j cx cy Cx Cy)
    (paid : Priced (geometry (pass I p F) q F') D₁ D₂ cx cy Cx Cy a b R kid H ε ((3/4)*η)) :
    Nonempty (Result I p q a b R ε η
      ⟨Rmin,H,D₁^h*D₂^j,max (2*h^2*D₁) (2^(h*u₁)*(2*j^2*D₂))⟩) := by
  let P := pass I p F
  let G := geometry P q F'
  let J := G.leaves D₁ D₂ cx cy Cx Cy
  let e : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let mk (k : Fin J.card) : Leaf I a b kid := {
    X := G.Xlist (e k)
    Y := G.Ylist (e k)
    E := G.Elist (e k)
    subX := (G.subsets (e k)).2.1
    subY := (G.subsets (e k)).2.2
    subE := (G.subsets (e k)).1
    ends := fun _ he => (G.openEdge he).2
    sizeX := paid.red (e k) (e k).property
    sizeY := paid.blue (e k) (e k).property }
  have reindex (f : (Σ _ : Signs (h*u₁), Signs (j*u₂)) → ℝ) :
      (∑ k : Fin J.card, f (e k)) = ∑ z ∈ J, f z :=
    (e.sum_comp (fun a : J => f a.val)).trans (sum_coe_sort J f)
  refine ⟨⟨∏ t, F t, ∏ i,∏ t,F' i t, hn, prod_ne_zero_iff.mpr (fun i _ => (hn' i).1),
    hd.trans (le_max_left ..), ?_, kid, paid.pos, paid.smaller, paid.comparable,
    J.card, Plan0.leaves_card_le, mk, ?_, ?_⟩⟩
  · apply le_trans _ (le_max_right ..)
    calc
      _ ≤ _ := totalDegree_finsetProd _ _
      _ ≤ ∑ _i : Signs (h*u₁), (2*j^2*D₂) := sum_le_sum fun i _ => (hn' i).2
      _ = _ := by simp [Signs]
  · have hx : wallSet P = wall I.E I.src p (∏ t, F t) := by
      ext v; simp only [P,wall,mem_wall,mem_filter]
    have hy : (∑ i ∈ firstKept P D₁ cx Cx, ((wallSet (G.second i)).card:ℝ)) ≤
        (wall I.E I.dst q (∏ i,∏ t, F' i t)).card := by
      exact_mod_cast merge_blue I p q F F' (firstKept P D₁ cx Cx)
    have hM := paid.coverage
    change (3/4:ℝ)*I.E.card ≤ ((wallSet P).card:ℝ) + _ + ∑ i ∈ J, ((G.Elist i).card:ℝ) at hM
    change (3/4:ℝ)*I.E.card ≤ _ + (∑ k, ((G.Elist (e k)).card:ℝ))
    rw [reindex (fun i => ((G.Elist i).card:ℝ)), ← hx]
    exact hM.trans (add_le_add (add_le_add le_rfl hy) le_rfl)
  · simpa only [sum_const, card_univ,Fintype.card_fin] using paid.weight

/-- Full normalized two-pass cut, including both native polynomial walls and all
strict packets. The only data-dependent hypotheses are those in `Available`. -/
theorem available_of_schedule {a b h j cx cy DX DY : ℕ} (s : Schedule a b h j cx cy)
    (ha : 0 < a) (hb : 0 < b) (hcx : cx ≤ h) (hcy : cy ≤ j) {ε : ℝ} (hε : 0 < ε) :
    Available.{u} a b h j cx cy DX DY ε := by
  intro η hη
  let Cx : ℝ := crossConst h cx DX
  let Cy : ℝ := crossConst j cy DY
  have hCx : 1 ≤ Cx := by dsimp [Cx]; exact_mod_cast (show 1 ≤ crossConst h cx DX from crossConst_pos ..)
  have hCy : 1 ≤ Cy := by dsimp [Cy]; exact_mod_cast (show 1 ≤ crossConst j cy DY from crossConst_pos ..)
  obtain ⟨k,R₀,H,_,_,atR⟩ := (eventually_priced.{u,u,u,0,0} s ha hb hcx hcy hCx hCy hε
    (show 0 < (3/4:ℝ)*η by positivity)).exists
  let D₁ := (2^k)^s.u
  let D₂ := (2^k)^s.v
  refine ⟨⟨R₀,H,D₁^h*D₂^j,max (2*h^2*D₁) (2^(h*(k*s.u))*(2*j^2*D₂))⟩,?_⟩
  intro R hR A B L I p q hX hY hx hy
  obtain ⟨f,f',hn,hd,hel,Z⟩ := double I p q (k*s.u) (k*s.v) hx hy
  have full := atR R hR (geometry (pass I p f) q f')
    (by simpa only [pow_mul] using Z) hX hY
  exact pack_at I p q f f' hn (by simpa only [pow_mul] using hd)
    (by simpa only [pow_mul] using hel) (by simpa only [pow_mul] using Z) full

end
end Polar24.Endpoint
