import Submission.Proof.SeedAmplifyReadout
import Submission.Proof.SeedAmplifyMarked

/-! # Uniform rational core at one ordinary physical frame

`rational_core` has one explicit local hypothesis `FewBad` on a fixed finite
menu of rational charts. It does *not* assume an amplifier, a packing oracle,
a recursively closed family of charts, or reconstruction of any child.
`exceptional` does not mention the recursion exponent. The witness programs
use only marks of the induced surviving table, even at internal nodes. -/
namespace SeedAmplify
noncomputable section
open Finset MesoPack
open scoped Classical

def survivors (G : Menu) (T : Table) (d : ℝ) := good G T (d/4)
def exceptional (G : Menu) (T : Table) (d : ℝ) := T.pins \ survivors G T d

theorem survivors_subset (G : Menu) (T : Table) (d : ℝ) : survivors G T d ⊆ T.pins := filter_subset ..

theorem outside (G : Menu) (T : Table) (d : ℝ) : T.pins \ exceptional G T d = survivors G T d :=
  Finset.sdiff_sdiff_eq_self (survivors_subset ..)

theorem exceptional_small {G : Menu} (few : FewBad G) (d : ℝ) (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ T : Table, N ≤ T.pins.card → Dense T d → ((exceptional G T d).card : ℝ) ≤ ε*vol T := by
  obtain ⟨N,h⟩ := few (d/4) (by positivity) ε hε
  exact ⟨N,fun T hn D => h T hn (fun p hp => (mul_le_mul_of_nonneg_right (by linarith : d/4 ≤ d) (Nat.cast_nonneg _)).trans (D p hp))⟩

/-- Root cleanup is hereditary with slack: V may omit further labels as long
as its total complement is small. No marks meeting that complement survive. -/
theorem clean_cut {G : Menu} {T : Table} {d : ℝ} (hd : 0 < d) (D : Dense T d) {V : Finset ℂ}
    (sub : V ⊆ survivors G T d) (miss : ((T.pins \ V).card : ℝ) ≤ (min d 1/8)*vol T) :
    Dense (cut T V) (d/2) ∧ ∀ p ∈ V, p ∈ good G (cut T V) (d/2) := by
  have hv := sub.trans (survivors_subset ..)
  have s : Sub (cut T V) T := cut_sub hv
  have eq : ((T.pins \ V).card : ℝ) + V.card = vol T := by exact_mod_cast card_sdiff_add_card_eq_card hv
  have dloss := miss.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_left d 1) (by norm_num : (0:ℝ) ≤ 8)) (Nat.cast_nonneg _))
  have nloss := miss.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_right d 1) (by norm_num : (0:ℝ) ≤ 8)) (Nat.cast_nonneg _))
  have half : vol T/2 ≤ (V.card : ℝ) := by linarith only [eq,nloss,(Nat.cast_nonneg T.pins.card : 0 ≤ vol T)]
  constructor
  · intro p hp
    have c : ((star T p).card : ℝ) ≤ (star (cut T V) p).card + 2*((T.pins \ V).card : ℝ) := by exact_mod_cast cut_degree T V p hp
    change (d/2)*V.card ≤ _
    linarith only [D p (hv hp),c,dloss,mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr (card_le_card hv)) hd.le]
  · intro p hp; apply mem_filter.mpr ⟨hp,s.ready (mem_filter.mp (sub hp)).2 ?_⟩
    change d/4*vol T/8 ≤ d/2*V.card/8
    linarith only [mul_le_mul_of_nonneg_left half hd.le]

/-- All sizes: small parents buy the survivors; the cleanup threshold never
depends on r. `cut` in the output enforces that even supporting sites survive. -/
theorem core_powers (G : Menu) (few : FewBad G) (r : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ C ≥ (0:ℝ), ∀ (T : Table) (m : ℕ), 0 < m → T.pins.card ≤ m^(r+1) → Dense T d →
    ∃ S ⊆ survivors G T d, (S.card : ℝ) ≤ C*m ∧ ∀ p ∈ survivors G T d,
      Built G (cut T (survivors G T d)) S (2*r) p := by
  obtain ⟨N,nb⟩ := exceptional_small few d hd (min d 1/8) (by positivity)
  obtain ⟨C,hC,rec⟩ := good_powers G few r (d/2) (by positivity)
  refine ⟨max N C,hC.trans (le_max_right ..),?_⟩
  intro T m hm sz D
  let V := survivors G T d
  have sub : V ⊆ T.pins := survivors_subset ..
  by_cases hn : N ≤ T.pins.card
  · obtain ⟨de,hg⟩ := clean_cut hd D (V := V) Subset.rfl (nb T hn D)
    obtain ⟨S,hS,c,run⟩ := rec (cut T V) m hm ((card_le_card sub).trans sz) de
    exact ⟨S,hS,c.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)),fun p hp => run p (hg p hp)⟩
  · have c : V.card ≤ N*m := (card_le_card sub).trans ((le_of_not_ge hn).trans (Nat.le_mul_of_pos_right N hm))
    exact ⟨V,Subset.rfl,(show (V.card : ℝ) ≤ N*(m:ℝ) by exact_mod_cast c).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)),fun _ hp => .seed hp⟩

/-- Transfer the integer-power budget to exactly n^(1/r), including n=0. -/
theorem root_budget {n r : ℕ} (hr : 0 < r) (V : Finset ℂ) (hv : V.card ≤ n) (P : Finset ℂ → Prop)
    {C : ℝ} (hC : 0 ≤ C) (buy : ∀ m : ℕ, 0 < m → n ≤ m^r → ∃ S ⊆ V, (S.card : ℝ) ≤ C*m ∧ P S) :
    ∃ S ⊆ V, (S.card : ℝ) ≤ (2*C)*(n:ℝ)^((r:ℝ)⁻¹) ∧ P S := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · obtain ⟨S,hs,_,prog⟩ := buy 1 (by decide) (Nat.zero_le _)
    have z := Nat.le_zero.mp ((card_le_card hs).trans hv)
    exact ⟨S,hs,by rw [z,Nat.cast_zero]; positivity,prog⟩
  let x := (n:ℝ)^((r:ℝ)⁻¹)
  have one : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast h) (by positivity)
  have m : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans_le one)
  have bound : n ≤ ⌈x⌉₊^r := by
    have p := pow_le_pow_left₀ (zero_le_one.trans one) (Nat.le_ceil x) r
    change ((n:ℝ)^((r:ℝ)⁻¹))^r ≤ _ at p
    rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hr.ne'] at p; exact_mod_cast p
  obtain ⟨S,hS,cs,prog⟩ := buy _ m bound
  have hi := Nat.ceil_lt_add_one (zero_le_one.trans one)
  change ∃ S ⊆ V, (S.card : ℝ) ≤ 2*C*x ∧ P S
  exact ⟨S,hS,by linarith only [cs,mul_le_mul_of_nonneg_left (show (⌈x⌉₊:ℝ) ≤ 2*x by linarith only [hi,one]) hC],prog⟩

/-- **Uniform rational core**, no specialization. A single o_d(n) exceptional
set; every fixed r≥1; all surviving pins; only actual surviving seeds. Every
scalar coefficient originates in the one finite rational menu G. -/
theorem rational_core (G : Menu) (few : FewBad G) (d : ℝ) (hd : 0 < d) :
    (∀ ε > (0:ℝ), ∃ N : ℕ, ∀ T : Table, N ≤ T.pins.card → Dense T d →
      ((exceptional G T d).card : ℝ) ≤ ε*vol T) ∧
    ∀ r : ℕ, 0 < r → ∃ C ≥ (0:ℝ), ∃ D : ℕ, 2*(r-1) ≤ D ∧ ∀ T : Table, Dense T d →
      let V := T.pins \ exceptional G T d
      ∃ S ⊆ V, (S.card : ℝ) ≤ C*vol T^((r:ℝ)⁻¹) ∧ ∀ p ∈ V,
        Built G (cut T V) S (2*(r-1)) p ∧ Readout S D p := by
  refine ⟨exceptional_small few d hd,?_⟩
  intro r hr; obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨C,hC,rec⟩ := core_powers G few j d hd
  refine ⟨2*C,by positivity,readBound G (2*j),by change 2*j ≤ max (2*j) _; exact le_max_left .. ,?_⟩
  intro T D; dsimp only; rw [outside]; simp only [Nat.add_one_sub_one]
  obtain ⟨S,hS,c,run⟩ := root_budget (Nat.succ_pos j) (survivors G T d) (card_le_card (survivors_subset ..)) _ hC
    (fun m hm sz => rec T m hm sz D)
  exact ⟨S,hS,c,fun p hp => ⟨run p hp,(run p hp).readout⟩⟩

/-- The unconditioned matched filtration of §§2–3, with the literal exponent. -/
theorem mesoscopic_seeds (t r : ℕ) (hr : 0 < r) (d : ℝ) (hd : 0 < d) : ∃ C ≥ (0:ℝ), ∀ T : Table,
    Dense T d → ∃ S ⊆ T.pins, (S.card : ℝ) ≤ C*vol T^((r:ℝ)⁻¹) ∧ ∀ p ∈ T.pins, Marked t T S (2*(r-1)) p := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨C,hC,rec⟩ := marked_powers t j d hd
  exact ⟨2*C,by positivity,fun T D => root_budget (Nat.succ_pos j) T.pins le_rfl _ hC (fun m hm sz => rec T m hm sz D)⟩

end
end SeedAmplify
