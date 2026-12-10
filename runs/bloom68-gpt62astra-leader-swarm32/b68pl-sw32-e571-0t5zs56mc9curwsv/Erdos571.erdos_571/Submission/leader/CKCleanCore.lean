import Submission.CKBound
import Submission.CKReadyDef
import Submission.CKPathCounting

/-! # Iterated pruning of overloaded windows

At stage `j`, count endpoint multiplicities in the union of all length-`j`
windows of the *current* family. All shorter windows inherit the preceding
bounds. A large fiber therefore avoids every forbidden set of the size needed
by the heavy-path estimate. Remove the long paths meeting any such fiber;
the extension estimate charges this deletion to the sparse heavy windows.
-/

open Finset SimpleGraph
open scoped Classical
namespace Erdos571.CK
universe v

/-- Bounded multiplicity for every window length up to `k`. -/
def WindowCaps {V : Type*} [Fintype V] {N : ℕ} (P : Finset (Word V N)) (k L : ℕ) : Prop :=
  ∀ j, 0 < j → j ≤ k → ∀ x y, (between (windows P j) x y).card ≤ L

/-- The heavy-path conclusion on arbitrary one-length families in a fixed graph. -/
def SparseWindows {V : Type*} [Fintype V] (G : SimpleGraph V) (j L M C d : ℕ) : Prop :=
  ∀ Bad : Finset (Word V j), Bad ⊆ seqPaths G j →
    (∀ x y, (between (windows Bad (j-1)) x y).card ≤ L) →
    (∀ p ∈ Bad, ∀ F : Finset V, F.card ≤ M →
      ∃ q ∈ between (seqPaths G j) (p 0) (p (Fin.last j)), Disjoint (inner q) F) →
    C * Bad.card ≤ Fintype.card V * d^j

/-- One-step words are uniquely determined by their endpoints. -/
private theorem caps_one {V : Type*} [Fintype V] {N : ℕ} (P : Finset (Word V N)) :
    WindowCaps P 1 1 := by
  intro j hj hj' x y
  have : j = 1 := by omega
  subst j
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨_,hax,hay⟩ := mem_between.mp ha
  obtain ⟨_,hbx,hby⟩ := mem_between.mp hb
  funext i
  fin_cases i
  · exact hax.trans hbx.symm
  · exact hay.trans hby.symm

/-- Charge the long-word losses to the sparse short windows. -/
private theorem charge {N j K d R b n : ℕ} (hj : j ≤ N) (hK : 0<K)
    (hb : (R * (N+1) * K^N) * b ≤ n * d^j) :
    R * ((N+1) * (K*d)^(N-j) * b) ≤ n*d^N := calc
  _ = (R*(N+1)*K^(N-j)*b) * d^(N-j) := by rw [mul_pow]; ring
  _ ≤ (R*(N+1)*K^N*b) * d^(N-j) := by gcongr; exact Nat.sub_le ..
  _ ≤ (n*d^j) * d^(N-j) := Nat.mul_le_mul_right _ hb
  _ = n*d^N := by rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hj]

/-- Prune at a single length `j ≥ 2` in one host. The next cap and charge do
not depend on the cardinality of that host. -/
private theorem prune_step {V : Type v} [Fintype V] {G : SimpleGraph V}
    {N j L M R K d : ℕ} (hj : 2 ≤ j) (hN : j ≤ N) (hK : 0<K)
    (P : Finset (Word V N)) (hP : P ⊆ seqPaths G N) (hcap : WindowCaps P (j-1) L)
    (hbad : SparseWindows G j L M (R*(N+1)*K^N) d)
    (hext : ∀ B : Finset (Word V j),
      (P.filter (fun p ↦ ∃ i, ∃ h : i+j≤N, cut p i j h ∈ B)).card ≤
        (N+1)*(K*d)^(N-j)*B.card) :
    ∃ P' ⊆ P, R * (P.card - P'.card) ≤ Fintype.card V*d^N ∧
      WindowCaps P' j (max L (M*((j+1)*(L*L)))) := by
  classical
  let Q := windows P j
  let T := M*((j+1)*(L*L))
  let Bad := Q.filter (fun q ↦ T < (between Q (q 0) (q (Fin.last j))).card)
  have hbQ : Bad ⊆ Q := filter_subset ..
  have hQG : Q ⊆ seqPaths G j := windows_subset_seqPaths hP j
  have hproper (r : ℕ) (hr : 0<r) (hr' : r<j) (x y : V) :
      (between (windows Q r) x y).card ≤ L :=
    (card_le_card (between_mono (windows_windows_subset P j r) x y)).trans
      (hcap r hr (by omega) x y)
  have hb := hbad Bad (hbQ.trans hQG) (fun x y ↦
    (card_le_card (between_mono (windows_mono hbQ _) x y)).trans
      (hproper _ (by omega) (by omega) x y)) (by
    intro p hp F hF
    obtain ⟨q,hq,hqF⟩ := avoid_inner_of_many Q (p 0) (p (Fin.last j)) hproper
      (mem_filter.mp hp).2 F hF
    exact ⟨q,between_mono hQG _ _ hq,hqF⟩)
  let hits (p : Word V N) := ∃ i, ∃ h : i+j≤N, cut p i j h ∈ Bad
  let keep := P.filter (fun p ↦ ¬hits p)
  have hk : keep ⊆ P := filter_subset ..
  have hh : (P.filter hits).card + keep.card = P.card := card_filter_add_card_filter_not hits
  have hnum : P.card - keep.card ≤ (N+1)*(K*d)^(N-j)*Bad.card := calc
    _ = (P.filter hits).card := by omega
    _ ≤ _ := hext Bad
  refine ⟨keep,hk,(Nat.mul_le_mul_left R hnum).trans (charge hN hK hb),?_⟩
  intro r hr hrj x y
  have hmon := card_le_card (between_mono (windows_mono hk r) x y)
  by_cases h : r = j
  · subst r
    apply le_trans _ (le_max_right L T)
    by_contra! ho
    obtain ⟨q,hq⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) ho)
    obtain ⟨hqw,hx,hy⟩ := mem_between.mp hq
    obtain ⟨p,hp,i,hi,he⟩ := mem_windows.mp hqw
    have hbadq : q ∈ Bad := mem_filter.mpr ⟨windows_mono hk j hqw,by
      rw [hx,hy]; exact ho.trans_le hmon⟩
    exact (mem_filter.mp hp).2 ⟨i,hi,he ▸ hbadq⟩
  · exact hmon.trans ((hcap r hr (by omega) x y).trans (le_max_left ..))

/-- Retained density once the total charged deletion is compared to the initial
number of injective paths. -/
private theorem finish_count {l n d total keep : ℕ} (hs : keep ≤ total) (hd : 2*(l+3) ≤ d)
    (ht : n*(d-(l+3))^(l+3) ≤ total)
    (he : ((l+1)*2^(l+4))*(total-keep) ≤ l*(n*d^(l+3))) :
    n*d^(l+3) ≤ 2^(l+4)*keep := by
  let N := l+3
  let A := 2^N
  have hpow : 2^(l+4) = 2*A := by change 2^((l+3)+1) = 2*2^(l+3); rw [pow_succ, Nat.mul_comm]
  have hcharge : 2*A*(total-keep) ≤ n*d^N := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos l)
    calc
      (l+1)*(2*A*(total-keep)) = ((l+1)*2^(l+4))*(total-keep) := by rw [hpow]; ring
      _ ≤ l*(n*d^N) := he
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ l)
  have hbig : n*d^N ≤ A*total := calc
    _ ≤ n*(2*(d-N))^N := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [N]; omega) N)
    _ = A*(n*(d-N)^N) := by rw [mul_pow]; dsimp [A]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ ht
  have hh := Nat.mul_add A (total-keep) keep
  rw [Nat.sub_add_cancel hs] at hh
  rw [Nat.mul_assoc] at hcharge
  rw [hpow, Nat.mul_assoc]
  change n*d^N ≤ 2*(A*keep)
  omega

/-- Dichotomy engine for any specified embedding property `Target`. The hypotheses
on single lengths have uniform constants: they are chosen before the host.
The same uniformity is preserved throughout the induction. -/
theorem clean_ready_of_sparse (l K : ℕ) (hK : 0<K) (Target : {V : Type v} → SimpleGraph V → Prop)
    (hheavy : ∀ j C L : ℕ, 2≤j → j≤l+1 → 0<C → 0<L → ∃ M d₀ : ℕ,
      ∀ {V : Type v} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
        d₀≤d → (∀v, d≤G.degree v ∧ G.degree v≤K*d) → G.IsBipartite → ¬ Target G →
        SparseWindows G j L M C d) :
    ∃ L d₀ : ℕ, ∀ {V : Type v} [Fintype V] [Nonempty V] (G : SimpleGraph V)
        [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d → (∀v, d≤G.degree v ∧ G.degree v≤K*d) →
        G.IsBipartite → ¬ Target G → Ready G l d L := by
  classical
  let N := l+3
  let R := (l+1)*2^(l+4)
  have stages (i : ℕ) (hi : i ≤ l) : ∃ L d₀ : ℕ, 0<L ∧
      ∀ {V : Type v} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ), d₀ ≤ d → (∀v, d≤G.degree v ∧ G.degree v≤K*d) → (G.IsBipartite ∧ ¬ Target G) →
        ∃ P : Finset (Word V N), P ⊆ seqPaths G N ∧
          R*((seqPaths G N).card - P.card) ≤ i*(Fintype.card V*d^N) ∧ WindowCaps P (i+1) L := by
    induction i with
    | zero =>
      refine ⟨1, 0, Nat.zero_lt_one, ?_⟩
      intro V _ _ G _ d hd hdeg hg
      exact ⟨seqPaths G N, Finset.Subset.rfl, by simp, caps_one _⟩
    | succ i ih =>
      obtain ⟨L,d₁,hL,h₁⟩ := ih (by omega)
      let j := i+2
      have hj : 2≤j := by dsimp [j]; omega
      have hjl : j≤l+1 := by dsimp [j]; omega
      have hN : j≤N := by dsimp [N]; omega
      let C := R*(N+1)*K^N
      have hC : 0<C := by dsimp [C,R]; positivity
      obtain ⟨M,d₂,h₂⟩ := hheavy j C L hj hjl hC hL
      refine ⟨max L (M*((j+1)*(L*L))), max d₁ d₂, hL.trans_le (le_max_left ..), ?_⟩
      intro V _ _ G _ d hd hdeg hg
      obtain ⟨P,hP,hloss,hcap⟩ := h₁ G d ((le_max_left ..).trans hd) hdeg hg
      have hcap' : WindowCaps P (j-1) L := hcap
      obtain ⟨P',hP',hstep,hcap'⟩ := prune_step hj hN hK P hP hcap'
        (h₂ G d ((le_max_right ..).trans hd) hdeg hg.1 hg.2)
        (card_meets_bad_window_le G (fun v ↦ (hdeg v).2) P hP)
      refine ⟨P',hP'.trans hP,?_,hcap'⟩
      have h₃ := card_le_card hP
      have h₄ := card_le_card hP'
      have hdiff : (seqPaths G N).card - P'.card = ((seqPaths G N).card-P.card) + (P.card-P'.card) := by omega
      rw [hdiff, Nat.mul_add, Nat.succ_mul]
      exact Nat.add_le_add hloss hstep
  obtain ⟨L,d₁,_,h₁⟩ := stages l le_rfl
  refine ⟨L,max d₁ (2*N),?_⟩
  intro V _ _ G _ d hd hdeg hbip htarget
  obtain ⟨P,hP,he,hcap⟩ := h₁ G d ((le_max_left ..).trans hd) hdeg ⟨hbip, htarget⟩
  exact ⟨P,hP,finish_count (card_le_card hP) ((le_max_right ..).trans hd)
    (card_seqPaths_lower G _ d (fun v ↦ (hdeg v).1)) he,hcap⟩

end Erdos571.CK
