import Submission.HeavyPrefix
import Submission.Choice

/-! From a large family of heavy paths to an anchored minimum-degree interface. -/
namespace Erdos571.Seq
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_prefWt_le (G : SimpleGraph V) (f : ℕ→ℕ) (X : Finset V) (j d : ℕ)
    (h : ∀ x : V, ((paths G (j-1)).filter (fun p => fst p = x)).card ≤ d^(j-1)) :
    ∑ z, prefWt G f j X z ≤ X.card*d^(j-1) := by
  classical
  calc _ = ∑ x ∈ X, ∑ z, (fibers (light G f (j-1)) x z).card := sum_comm
       _ ≤ ∑ _ ∈ X, d^(j-1) := by
         apply sum_le_sum; intro x _
         calc _ ≤ ∑ z : V, (((paths G (j-1)).filter (fun p => fst p=x)).filter (fun p => lst p=z)).card := by
                apply sum_le_sum; intro z _
                apply card_le_card; intro p hp
                obtain ⟨hp, hx, hz⟩ := mem_fibers.mp hp
                exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_paths.mpr (mem_adm.mp (mem_light.mp hp).1).1, hx⟩, hz⟩
              _ = _ := (card_eq_sum_card_fiberwise (s := (paths G (j-1)).filter (fun p => fst p=x)) (t := univ)
                (f := lst) (by simp [Set.MapsTo])).symm
              _ ≤ _ := h x
       _ = _ := by simp

theorem many_heavy_interface (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (f : ℕ → ℕ) {d K E j h m : ℕ}
    (dpos : 0 < d) (Kpos : 0 < K) (Epos : 0 < E) (Dpos : 0 < f (j-1))
    (b1 : f 1 = 1) (hj : 2 ≤ j)
    (hdeg : ∀ v, G.degree v ≤ K*d)
    (hw : ∀ x : V, ((paths G (j-1)).filter (fun p => fst p = x)).card ≤ (K*d)^(j-1))
    (hmany : Fintype.card V * d^j ≤ E * (heavy G f j).card)
    (hd : 4*(E*f (j-1))*K^(j-1)*(h+1) ≤ d)
    (hf : 2*m*(2*(E*f (j-1))*K^(j-1)) * (K^j*(2*(E*f (j-1))*K*(4*(E*f (j-1))*K^(j-1)*K)^h)+K*f (j-1)) < f j) :
    ∃ v : V, ∃ P s t : Finset V, P.card=h ∧ s.Nonempty ∧ t.Nonempty ∧
      (∀ x∈P, G.Adj v x) ∧
      (∀ x∈P, ∀ y∈s, f j < (fibers (adm G f j) x y).card) ∧
      (∀ y∈s, m ≤ (t.filter (G.Adj y)).card) ∧ (∀ z∈t, m ≤ (s.filter (fun y=>G.Adj y z)).card) := by
  classical
  let i : Fin (j+1) := ⟨1, by omega⟩
  obtain ⟨v, hv⟩ := exists_fixed_atPos i (heavy G f j) hmany
  let T := atPos (heavy G f j) i v
  let X := G.neighborFinset v
  let U := (paths G (j-1)).filter (fun p => fst p = v)
  let Y := U.image lst
  let rich (x y : V) := f j < (fibers (adm G f j) x y).card
  have hX : X.card ≤ K*d := by simpa [X] using hdeg v
  have hY : Y.card ≤ K^(j-1)*d^(j-1) := by rw [← mul_pow]; exact card_image_le.trans (hw v)
  have dense : T.card ≤ f (j-1) * Heavy.edges rich X Y := by
    apply fixed_heavy_dense G f b1 hj v X Y
    · intro p hp
      obtain ⟨hp, hvp⟩ := mem_atPos.mp hp
      have had := (mem_adm.mp (mem_heavy.mp hp).1).1.1 (⟨0, by omega⟩ : Fin j)
      apply (G.mem_neighborFinset _ _).mpr
      rw [← hvp]; exact had.symm
    · intro p hp
      obtain ⟨hp, hvp⟩ := mem_atPos.mp hp
      let q := sub p 1 (j-1) (by omega)
      apply mem_image.mpr
      refine ⟨q, mem_filter.mpr ⟨mem_paths.mpr ((mem_adm.mp (mem_heavy.mp hp).1).1.sub _ _ _), ?_⟩, ?_⟩
      · exact hvp
      · simp only [q,lst,sub, Fin.last]; congr 2; omega
  have e : d*d^(j-1) = d^j := by rw [← Nat.pow_succ']; congr 1; omega
  have hE : d*d^(j-1) ≤ E*f (j-1) * Heavy.edges rich X Y := by
    rw [e]; have := Nat.mul_le_mul_left E dense; dsimp only [T] at this; nlinarith
  have hsU := sum_prefWt_le G f X j (K*d) hw
  have eK : K*K^(j-1) = K^j := by rw [← Nat.pow_succ']; congr 1; omega
  have hsum : (∑ z, prefWt G f j X z) ≤ K^j*d*d^(j-1) := by
    have := Nat.mul_le_mul_right ((K*d)^(j-1)) hX
    simp only [← eK, mul_pow] at *
    nlinarith
  obtain ⟨P, hPX, hc, s, hsY, t', ht', hn, hnt, ha, hL, hR⟩ := Heavy.heavy_interface
    rich G.Adj X Y univ (prefWt G f j X) d (d^(j-1)) (E*f (j-1)) K (K^(j-1)) (K^j)
    (K*f (j-1)) (f j) h m hd (by positivity) (by positivity) Kpos (by positivity) hX hY hE
    (fun z _ => le_trans (prefWt_le G f j X z) (by calc X.card*f (j-1) ≤ (K*d)*f (j-1) := Nat.mul_le_mul_right _ hX
                                                      _ = _ := by ring)) hsum
    (fun s _ => heavy_weighted_pairs G f (by omega) X s) hf
  exact ⟨v, P, s, t', hc, hn, hnt, fun x hx => (G.mem_neighborFinset _ _).mp (hPX hx), ha, hL, hR⟩

end Erdos571.Seq
