import Submission.HeavyInterface
import Submission.PathCounts
import Submission.ExtractRecords

/-! # Uniform path-length thresholds by induction

The obstruction `HeavyStep` prevents any large family with (i) all proper subwords
light and (ii) many paths over each endpoint pair. Split such a family at any
pinned interior to apply the obstruction, retaining uniform thresholds through
every proper length.
-/

namespace Erdos571.Routing
open Function Finset SimpleGraph

open Classical in
private theorem card_ends_through_le {W : Type*} {j F : ℕ} (A : Finset (Word W j))
    (T : (m : ℕ) → Finset (Word W m))
    (hseg : ∀ p ∈ A, ∀ i m : ℕ, ∀ h : i+m ≤ j, 0 < m → m < j → Word.seg p i m h ∈ T m)
    (hf : ∀ m, 0 < m → m < j → ∀ e : W × W, ((T m).filter (fun q ↦ Word.ends q = e)).card ≤ F)
    (e : W × W) (w : W) :
    (A.filter (fun p ↦ Word.ends p = e ∧ Word.Through p w)).card ≤ j * F ^ 2 := by
  let P := A.filter fun p ↦ Word.ends p = e
  let B (i : ℕ) : Finset (Word W j) := if h : i < j then
      P.filter fun p ↦ p ⟨i, by omega⟩ = w else ∅
  let I := Finset.Ico 1 j
  have hB (i : ℕ) (hi : i ∈ I) : (B i).card ≤ F^2 := by
    obtain ⟨hi0, hij⟩ := Finset.mem_Ico.mp hi
    have hh := card_pinned_split_le i (by omega : i ≤ j) P (T i) (T (j-i)) e.1 w e.2
      (fun p hp ↦ (mem_filter.mp hp).2)
      (fun p hp ↦ hseg p (mem_filter.mp hp).1 0 i (by omega) hi0 hij)
      (fun p hp ↦ hseg p (mem_filter.mp hp).1 i (j-i) (by omega) (by omega) (by omega))
    simpa only [B, dif_pos hij, sq] using hh.trans (Nat.mul_le_mul (hf i hi0 hij _)
      (hf (j-i) (by omega) (by omega) _))
  calc
    _ ≤ (I.biUnion B).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hp, he, i, hi, hi', hhit⟩ := mem_filter.mp hp
      refine mem_biUnion.mpr ⟨i.val, mem_Ico.mpr ⟨hi, hi'⟩, ?_⟩
      simpa only [B, dif_pos hi', P, mem_filter] using And.intro (And.intro hp he) hhit
    _ ≤ ∑ i ∈ I, (B i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ I, F^2 := sum_le_sum hB
    _ ≤ j*F^2 := by simp only [I, Nat.card_Ico, sum_const, nsmul_eq_mul, Nat.cast_id]; gcongr; omega

/-- A single pair of endpoints determines a one-edge word. -/
private theorem injective_ends_one {W : Type*} : Injective (Word.ends (V := W) (l := 1)) := by
  intro p q h
  funext i
  have hs := Prod.mk.inj h
  fin_cases i
  · exact hs.1
  · exact hs.2

open Classical in
/-- The forbidden dense configuration yields a uniform hierarchy of light and
rare-heavy path families. -/
theorem hasLightLayers_of_heavy {V E : Type*} (L : Apex.Pattern V E) (k : ℕ)
    (HH : HeavyStep L k) : HasLightLayers L k := by
  intro K z hK hz
  suffices ∀ s, s ≤ k → ∃ F d₀ : ℕ, ∀ (n : ℕ) [Nonempty (Fin n)]
      (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d →
      (L.subGraph k).Free G → (∀ w, G.degree w ≤ K*d) →
      ∃ T B, LightLayers G d (s+1) z F T B from this k le_rfl
  intro s hs
  induction s with
  | zero =>
    refine ⟨1,0,fun n _ G _ d _ _ _ ↦ ⟨validWords G, fun _ ↦ ∅, ?_, ?_, ?_⟩⟩
    · intro j hj hj' e
      have he : j = 1 := by omega
      subst j
      apply card_le_one.mpr
      intro p hp q hq
      exact injective_ends_one ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    · simp
    · exact fun j _ _ p hp _ ↦ Or.inl (mem_validWords.mpr hp)
  | succ s ih =>
    obtain ⟨F, dF, hF⟩ := ih (by omega)
    let j := s+2
    have hj : 2 ≤ j := by dsimp [j]; omega
    have hj' : j ≤ k+1 := by dsimp [j]; omega
    obtain ⟨M, dM, force⟩ := HH K z j (j*F^2 + 1) hK hz hj hj' (by positivity)
    refine ⟨max F M, max dF dM, ?_⟩
    intro n hn G hG d hd hfree hdeg
    obtain ⟨T, B, tfib, bsmall, tprev⟩ := hF n G d ((le_max_left ..).trans hd) hfree hdeg
    let ok (p : Word (Fin n) j) : Prop :=
      ∀ i m : ℕ, ∀ h : i+m ≤ j, 0 < m → m < j → Word.seg p i m h ∈ T m
    let A := (validWords G j).filter ok
    let fib (e : Fin n × Fin n) := A.filter fun p ↦ Word.ends p = e
    let light := A.filter fun p ↦ (fib (Word.ends p)).card < M
    let heavy := A.filter fun p ↦ M ≤ (fib (Word.ends p)).card
    have hre (e) (he : e ∈ heavy.image Word.ends) : M ≤ (heavy.filter (fun p ↦ Word.ends p = e)).card := by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      have hm := (mem_filter.mp hp).2
      change M ≤ (fib (Word.ends p)).card at hm
      apply hm.trans
      apply card_le_card
      intro q hq
      obtain ⟨hq, hq'⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq, by simpa only [hq'] using hm⟩, hq'⟩
    have hpin := card_ends_through_le heavy T (fun p hp ↦ (mem_filter.mp (mem_filter.mp hp).1).2)
      (F := F) (fun m hm hm' e ↦ by
        convert! tfib m hm (by dsimp [j] at hm'; omega) e using 1
        congr!)
    have rare : z*heavy.card ≤ n*d^j := by
      by_contra! hh
      exact hfree (force n G d heavy ((le_max_right ..).trans hd) hdeg
        (fun p hp ↦ mem_validWords.mp (mem_filter.mp (mem_filter.mp hp).1).1)
        hh.le hre (fun e w ↦ by
          convert! (hpin e w).trans (Nat.le_succ (j*F^2)) using 1
          congr!))
    have hl (e) : (light.filter (fun p ↦ Word.ends p = e)).card ≤ M := by
      by_cases hm : (fib e).card < M
      · exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans hm.le
      · have he : light.filter (fun p ↦ Word.ends p = e) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨hpl, hp'⟩ := mem_filter.mp hp
          have := (mem_filter.mp hpl).2
          exact hm (by simpa only [hp'] using this)
        simp [he]
    refine ⟨Function.update T j light, Function.update B j heavy, ?_, ?_, ?_⟩
    · intro m hm hm' e
      rcases eq_or_ne m j with rfl | hne
      · simpa only [update_self] using (hl e).trans (le_max_right F M)
      · simpa only [update_of_ne hne] using (tfib m hm (by dsimp [j] at hne; omega) e).trans (le_max_left F M)
    · intro m hm hm'
      rcases eq_or_ne m j with rfl | hne
      · simpa only [update_self] using rare
      · simpa only [update_of_ne hne] using bsmall m hm (by dsimp [j] at hne; omega)
    · intro m hm hm' p hv hproper
      have hproper' (i r : ℕ) (hh : i+r ≤ m) (hr0 : 0 < r) (hr : r < m) :
          Word.seg p i r hh ∈ T r := by
        simpa only [update_of_ne (show r ≠ j by dsimp [j]; omega)] using hproper i r hh hr0 hr
      rcases eq_or_ne m j with rfl | hne
      · rw [update_self, update_self]
        have hA : p ∈ A := mem_filter.mpr ⟨mem_validWords.mpr hv, hproper'⟩
        rcases lt_or_ge (fib (Word.ends p)).card M with h | h
        · exact Or.inl (mem_filter.mpr ⟨hA, h⟩)
        · exact Or.inr (mem_filter.mpr ⟨hA, h⟩)
      · rw [update_of_ne hne, update_of_ne hne]
        exact tprev m hm (by dsimp [j] at hne; omega) p hv hproper'

end Erdos571.Routing
