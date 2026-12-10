import Submission.Light.PLSample
import Submission.Light.PLMarked

/-! # The hereditary induction hypothesis supplies good private ports -/
namespace PP.PL
open Filter Finset
noncomputable section
open Classical
local instance portProofFinDecEq {n : ℕ} : DecidableEq (Fin n) := fun _ _ => propDecidable _

/-- The sample uses only two forced black vertices and J white ones per
arc. Thus its edge prefactor, and consequently the IH allowance ε, do not
depend on the path cap B. -/
theorem ports_of_light {β : ℝ} (hb : 0≤β) {K : ℕ} (hK : 1≤K) (U : Page) (hk : 0<U.k)
    (g : ℕ) (hg : g∈U.hubs) (IH : LightBound U β) : PortLaw β K U g := by
  apply portLaw_of_extract hb hK U g IH; intro s hs H J q side
  let D := (q+1)*(2*(H+1))*2^(J+2)
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨1/(D:ℝ),by positivity,2*(H+1)*(J+1),?_⟩
  intro w hd many
  let bad := badPorts U g s H J w side
  have hw (z : Fin w.n) : ∃ S F : Finset (Fin w.n), z∈bad → S⊆w.G.neighborFinset z ∧ w.d≤H*S.card ∧ z∉F ∧ F.card≤J ∧
      ¬∃ f : Fin s→Pos→Fin w.n, Fits U s w.G f ∧ (∀ i, f i (.direct g)=z ∧ f i (.hub g)∈S) ∧ ∀ i x, x∈U.vertices → f i x∉F := by
    by_cases hz : z∈bad
    · have h := (mem_filter.mp hz).2.2; unfold GoodPort at h
      push Not at h; obtain ⟨S,hS,hSd,F,hn,hF,hf⟩ := h
      exact ⟨S,F,fun _ => ⟨hS,hSd,hn,hF,by push Not; exact hf⟩⟩
    · exact ⟨∅,∅,fun h => (hz h).elim⟩
  choose S F spec using hw
  let V := Fin w.n
  let N (x : V) := S x\F x
  let E := (bad×ˢ(univ : Finset V)).filter fun p => p.2∈N p.1
  have facts (p : V×V) (hp : p∈E) : p.1∈bad ∧ p.2∈S p.1 ∧ p.2∉F p.1 := ⟨(mem_product.mp (mem_filter.mp hp).1).1,mem_sdiff.mp (mem_filter.mp hp).2⟩
  have count : E.card = ∑ z∈bad, (N z).card := by
    rw [card_eq_sum_card_fiberwise (show (↑E:Set (V×V)).MapsTo Prod.fst bad from fun p hp => (facts p hp).1)]
    apply sum_congr rfl; intro z hz
    have eq : E.filter (fun e => e.1=z)={z}×ˢ(N z) := by
      ext ⟨x,y⟩; by_cases hx : x=z
      · subst x; simp [E,hz]
      · simp [E,hx,Ne.symm hx]
    rw [eq,card_product,card_singleton,one_mul]
  have num z (hz : z∈bad) : w.d ≤ (2*(H+1))*(N z).card := by
    obtain ⟨_,hsz,_,hF,_⟩ := spec z hz
    have h := card_le_card_sdiff_add_card (s := S z) (t := F z)
    have h₁ := Nat.mul_le_mul_left H h; have h₂ := Nat.mul_le_mul_left H hF
    change _ ≤ H*((N z).card+(F z).card) at h₁; nlinarith only [hsz,h₁,h₂,hd]
  have hsum := sum_le_sum (s := bad) (fun z hz => num z hz)
  simp only [sum_const,nsmul_eq_mul,← mul_sum,← count,Nat.cast_id] at hsum
  have htotal : w.n*w.d ≤ (q+1)*(2*(H+1))*E.card := by
    have hh := Nat.mul_le_mul_right w.d many.le; change w.n*w.d≤q*bad.card*w.d at hh
    nlinarith only [hh,Nat.mul_le_mul_left q hsum]
  let yes (p : V×V) : Finset V := {p.1,p.2}
  obtain ⟨Z,hZ⟩ := colour_sample E yes (fun p => F p.1) (J+2)
    (by intro p hp; have h := facts p hp; apply disjoint_left.mpr; intro x hx; rcases mem_insert.mp hx with rfl|h'
        · exact (spec p.1 h.1).2.2.1
        · exact (mem_singleton.mp h') ▸ h.2.2)
    (by intro p hp; have h := card_union_le (yes p) (F p.1); have h₂ := (spec p.1 (facts p hp).1).2.2.2.1
        have h₁ : (yes p).card≤2 := (card_insert_le ..).trans_eq (by simp)
        omega)
  let edges := E.filter (fun p => yes p⊆Z ∧ Disjoint (F p.1) Z)
  have hbound : w.n*w.d ≤ D*edges.card := htotal.trans ((Nat.mul_le_mul_left _ hZ).trans_eq (by dsimp [D,edges]; ring))
  obtain ⟨G,leG,he,b,hno⟩ := marked_subgraph hk hs hg w.G w.col w.proper side S F Z edges
    (by intro p hp; obtain ⟨h,hyes,hno⟩ := mem_filter.mp hp; obtain ⟨hz,hs',_⟩ := facts p h
        exact ⟨(w.G.mem_neighborFinset ..).mp ((spec _ hz).1 hs'),(mem_filter.mp hz).2.1,hyes (mem_insert_self ..),hyes (mem_insert_of_mem (mem_singleton_self _)),hs',hno⟩)
    (fun p hp => (spec _ (facts p (mem_filter.mp hp).1).1).2.2.2.2)
  refine ⟨G,leG,?_,b,hno⟩
  have H := hbound.trans (Nat.mul_le_mul_left D he)
  have hD' : 0<(D:ℝ) := by exact_mod_cast hD
  rw [one_div,mul_assoc,inv_mul_le_iff₀ hD']; exact_mod_cast H

end
end PP.PL
