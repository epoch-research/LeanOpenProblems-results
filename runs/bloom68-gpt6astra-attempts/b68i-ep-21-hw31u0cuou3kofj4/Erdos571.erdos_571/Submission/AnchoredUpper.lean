import Submission.AnchoredAuxiliary
import Submission.UpperRegularization
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Ordinary upper bounds for the two-anchor operation

The finite argument counts clean paths, averages vertex roles, fixes both
anchors, and constructs an ordinary compatible auxiliary graph. Constants are
uniform in the host and its degree scale. In particular, the proof includes
`k=1` with no cleaning or interior vertices.
-/
set_option maxHeartbeats 800000

open scoped BigOperators
open SimpleGraph Finset PathCounting PathCleaning AnchoredGraph Filter Asymptotics
namespace AnchoredUpper

universe u v w

/-- The denominator-free finite extremal inequality behind the transfer. -/
theorem exists_degree_count {U W : Type*} [Fintype U] [Fintype W]
    (B : U → W → Prop) (hB : (base B).Connected)
    (k K : ℕ) (hk : 1 ≤ k) (hK : 0 < K) :
    ∃ A d₀ : ℕ, 0 < A ∧ 0 < d₀ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d →
        (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) → (Tk B k).Free G →
        ∃ N : ℕ, N ≤ 2*K*d ∧ d^(k+2) ≤ Fintype.card V * A * extremalNumber N (base B) := by
  classical
  obtain ⟨L,D,hL,hclean⟩ := exists_many_clean.{u} B k K hK
  let C := 2^(k+3) * (k+3)^(k+3)
  let A := C * k * selectionCapacity L k + 1
  refine ⟨A,max 1 D,by dsimp [A]; omega,by omega,?_⟩
  intro V _ _ _ G _ d hd hlo hhi hfree
  have hdpos : 0 < d := by omega
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hc := hclean V G d ((le_max_right _ _).trans hd) hlo hhi hfree
  obtain ⟨c,hr⟩ := exists_roles (by omega : 0 < k+2+1) (goodPaths G L k (k+2))
    (fun p hp => ((mem_goodPaths G L k (k+2) p).mp hp).1.2)
  let R := (goodPaths G L k (k+2)).filter (fun p => ∀ i, c (p i) = i)
  let fiber (e : V × V) := R.filter (fun p => (p 0,p (Fin.last (k+2))) = e)
  obtain ⟨e,_,he⟩ := Finset.exists_max_image univ (fun e : V × V => (fiber e).card) univ_nonempty
  let P := fiber e
  have hfiber : R.card ≤ P.card * (Fintype.card V * Fintype.card V) := by
    have hh := card_le_mul_card_image_of_maps_to
      (f := fun p : Fin (k+2+1) → V => (p 0,p (Fin.last (k+2))))
      (s := R) (t := univ) (fun _ _ => mem_univ _) P.card he
    simpa only [card_univ,Fintype.card_prod] using hh
  have hmass : d^(k+2) ≤ Fintype.card V * C * P.card := by
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card V) _ hn
    calc
      Fintype.card V * d^(k+2) ≤ 2^(k+3) * (goodPaths G L k (k+2)).card := hc
      _ ≤ 2^(k+3) * ((k+2+1)^(k+2+1) * R.card) := Nat.mul_le_mul_left _ hr
      _ ≤ 2^(k+3) * ((k+2+1)^(k+2+1) * (P.card * (Fintype.card V * Fintype.card V))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfiber)
      _ = _ := by dsimp [C]; ring
  have hpne : P.Nonempty := by
    apply card_pos.mp
    by_contra h
    have hz : P.card = 0 := by omega
    rw [hz,mul_zero] at hmass
    exact (not_le_of_gt (pow_pos hdpos _)) hmass
  have hP (p : Fin (k+2+1) → V) (hp : p ∈ P) :
      IsSimplePath G p ∧ CleanUpTo G L k p ∧ p 0 = e.1 ∧ p (Fin.last (k+2)) = e.2 := by
    obtain ⟨hr,hpair⟩ := mem_filter.mp hp
    have hg := (mem_goodPaths G L k (k+2) p).mp (mem_filter.mp hr).1
    exact ⟨hg.1,hg.2,congrArg Prod.fst hpair,congrArg Prod.snd hpair⟩
  have hrole (p : Fin (k+2+1) → V) (hp : p ∈ P) : ∀ i, c (p i) = i :=
    (mem_filter.mp (mem_filter.mp hp).1).2
  obtain ⟨p,hp⟩ := hpne
  have ha : c e.1 = 0 := by rw [← (hP p hp).2.2.1]; exact hrole p hp 0
  have hb : c e.2 = Fin.last (k+2) := by rw [← (hP p hp).2.2.2]; exact hrole p hp _
  obtain ⟨S,hS,hdis,hsel⟩ := select_paths G L k hk e.1 e.2 P hP
  obtain ⟨N,hN,haux⟩ := compatible_auxiliary G B hB k hk e.1 e.2 c ha hb S
    (fun q hq => ⟨(hP q (hS hq)).1,(hP q (hS hq)).2.2.1,
      (hP q (hS hq)).2.2.2,hrole q (hS hq)⟩) hdis hfree
  refine ⟨N,hN.trans ?_,?_⟩
  · calc
      G.degree e.1 + G.degree e.2 ≤ K*d+K*d := Nat.add_le_add (hhi e.1) (hhi e.2)
      _ = 2*K*d := by ring
  · calc
      _ ≤ Fintype.card V * C * P.card := hmass
      _ ≤ Fintype.card V * C * (S.card * k * selectionCapacity L k) := Nat.mul_le_mul_left _ hsel
      _ ≤ Fintype.card V * C * (extremalNumber N (base B) * k * selectionCapacity L k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ haux))
      _ = Fintype.card V * (C*k*selectionCapacity L k) * extremalNumber N (base B) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp [A]; omega))

/-- A pointwise extremal hypothesis gives the exact almost-regular degree
power `k+1-β`. The degree multiplier may be real. -/
theorem exists_degree_bound {U W : Type*} [Fintype U] [Fintype W]
    (B : U → W → Prop) (hB : (base B).Connected)
    (k : ℕ) (hk : 1 ≤ k) (β : ℝ) (hβ : 0 ≤ β)
    (C : ℝ) (hC : 0 < C)
    (hupper : ∀ n : ℕ, (extremalNumber n (base B) : ℝ) ≤ C * (n : ℝ)^(1+β))
    (K : ℝ) (hK : 0 < K) :
    ∃ A : ℝ, ∃ d₀ : ℕ, 0 < A ∧ 0 < d₀ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d →
        (∀ v, d ≤ G.degree v) → (∀ v, (G.degree v : ℝ) ≤ K*d) → (Tk B k).Free G →
        (d : ℝ)^((k : ℝ)+1-β) ≤ A * Fintype.card V := by
  obtain ⟨J,hJ⟩ := exists_nat_gt K
  have hJpos : 0 < J := by exact_mod_cast hK.trans hJ
  obtain ⟨A,D,hA,hD,hcount⟩ := exists_degree_count.{u} B hB k J hk hJpos
  refine ⟨(A : ℝ)*C*(2*(J : ℝ))^(1+β),D,by positivity,hD,?_⟩
  intro V _ _ _ G _ d hd hlo hhi hfree
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast hD.trans_le hd
  have hjpos : 0 < (J : ℝ) := by exact_mod_cast hJpos
  have hhi' : ∀ v, G.degree v ≤ J*d := by
    intro v
    have hh := (hhi v).trans (mul_le_mul_of_nonneg_right hJ.le (Nat.cast_nonneg d))
    exact_mod_cast hh
  obtain ⟨N,hN,hc⟩ := hcount V G d hd hlo hhi' hfree
  have hN' : (N : ℝ) ≤ (2*(J : ℝ)) * d := by exact_mod_cast hN
  have hpow : (N : ℝ)^(1+β) ≤ (2*(J : ℝ))^(1+β) * (d : ℝ)^(1+β) := by
    rw [← Real.mul_rpow (by positivity) hdpos.le]
    exact Real.rpow_le_rpow (by positivity) hN' (by linarith)
  have hc' : (d : ℝ)^(k+2) ≤ (Fintype.card V : ℝ) * A * (extremalNumber N (base B) : ℝ) :=
    by exact_mod_cast hc
  have hbound : (d : ℝ)^(k+2) ≤
      ((A : ℝ)*C*(2*(J : ℝ))^(1+β) * Fintype.card V) * (d : ℝ)^(1+β) := by
    calc
      _ ≤ (Fintype.card V : ℝ) * A * (C * (N : ℝ)^(1+β)) :=
        hc'.trans (mul_le_mul_of_nonneg_left (hupper N) (by positivity))
      _ ≤ (Fintype.card V : ℝ) * A * (C * ((2*(J : ℝ))^(1+β) * (d : ℝ)^(1+β))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC.le) (by positivity)
      _ = _ := by ring
  have heq : (d : ℝ)^(k+2) = (d : ℝ)^((k : ℝ)+1-β) * (d : ℝ)^(1+β) := by
    rw [← Real.rpow_add hdpos]
    rw [show (k : ℝ)+1-β+(1+β) = (k+2 : ℕ) by push_cast; ring,Real.rpow_natCast]
  rw [heq] at hbound
  exact (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hdpos (1+β))).mp hbound

/-- Ordinary upper transfer, with the analytic regularization interface
explicit. All finite combinatorics are proved above. -/
theorem ordinary_upper_of_conversion (hreg : UpperConversion.{max v w})
    {U : Type v} {W : Type w} [Fintype U] [Fintype W]
    (B : U → W → Prop) (hB : (base B).Connected)
    (k : ℕ) (hk : 1 ≤ k) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hupper : Upper (base B) (1+β)) :
    Upper (Tk B k) (1+1/((k : ℝ)+1-β)) := by
  classical
  obtain ⟨C,hC,hCbound⟩ := uniform_bound_of_upper (base B) (1+β) (by linarith) hupper
  apply hreg (Vertex B k) (Tk B k) ((k : ℝ)+1-β)
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  · intro K hK
    exact exists_degree_bound B hB k hk β hβ0 C hC hCbound K hK

/-- **Ordinary two-anchor upper transfer.** If `ex(n,B)=O(n^(1+β))`,
then `ex(n,T_k(B))=O(n^(1+1/(k+1-β)))`. Every combinatorial and
regularization step is proved; this statement has no external hypotheses. -/
theorem ordinary_upper {U W : Type*} [Fintype U] [Fintype W]
    (B : U → W → Prop) (hB : (base B).Connected)
    (k : ℕ) (hk : 1 ≤ k) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hupper : Upper (base B) (1+β)) :
    Upper (Tk B k) (1+1/((k : ℝ)+1-β)) :=
  ordinary_upper_of_conversion UpperRegularization.conversion B hB k hk β hβ0 hβ1 hupper

/-- The same result with the asymptotic notation expanded. -/
theorem extremalNumber_Tk_isBigO {U W : Type*} [Fintype U] [Fintype W]
    (B : U → W → Prop) (hB : (base B).Connected)
    (k : ℕ) (hk : 1 ≤ k) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hupper : IsBigO atTop (fun n : ℕ => (extremalNumber n (base B) : ℝ))
      (fun n : ℕ => (n : ℝ)^(1+β))) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n (Tk B k) : ℝ))
      (fun n : ℕ => (n : ℝ)^(1+1/((k : ℝ)+1-β))) :=
  ordinary_upper B hB k hk β hβ0 hβ1 hupper

end AnchoredUpper
