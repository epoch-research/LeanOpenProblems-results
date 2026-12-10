import Submission.CaptureClean

/-! # From soft paths to one of the two embedding tests

A small set of soft diagonals does not bound the number of paths if multiplicities
grow. The alternative here is an actual high-codegree test **in the surviving graph**.
All quantifiers and error thresholds are uniform over ordinary finite hosts. -/
namespace E713.Capture
open Finset Function SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {Γ G : SimpleGraph V}

/-- Charge low multiplicity to distinct diagonals and high multiplicity to the root
set at the *middle* vertex. Repeated completions do not inflate either score. -/
theorem path_dichotomy (Γ G : SimpleGraph V) (a k : ℕ) : (paths Γ G a).card ≤
    k*(pairs (Diag Γ G a) univ univ).card + ∑ v, (pairs (High Γ k) (N Γ v) (N Γ v)).card := by
  let E := pairs (Diag Γ G a) univ univ
  let small (q : V × V) := if cg Γ q.1 q.2 < k then (common Γ q.1 q.2).image (fun v => (q,v)) else ∅
  let large (v : V) := (pairs (High Γ k) (N Γ v) (N Γ v)).image (fun q => (q,v))
  have sub : paths Γ G a ⊆ E.biUnion small ∪ univ.biUnion large := by
    rintro ⟨⟨x,y⟩,v⟩ hp; obtain ⟨z,h⟩ := mem_paths.mp hp
    by_cases hk : cg Γ x y < k
    · apply mem_union_left; apply mem_biUnion.mpr; refine ⟨(x,y),?_,?_⟩
      · exact mem_filter.mpr ⟨by simp, v,z,h⟩
      · simp only [small,if_pos hk]; exact mem_image_of_mem _ (memCommon.mpr ⟨h.bx.symm,h.by'.symm⟩)
    · apply mem_union_right; apply mem_biUnion.mpr; refine ⟨v,mem_univ _,mem_image_of_mem _ ?_⟩
      simp only [pairs,mem_filter,mem_product]; exact ⟨⟨memN.mpr h.bx,memN.mpr h.by'⟩,h.xy,le_of_not_gt hk⟩
  have sm (q : V × V) : (small q).card ≤ k := by
    dsimp only [small]; split_ifs with h; · exact card_image_le.trans h.le
    · simp
  rw [mul_comm k]
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (card_biUnion_le_card_mul _ _ _ (fun q _ => sm q))
    (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))))

/-- Explicit uniform scales used in reducing the high-root alternative. -/
def rootD (q D : ℕ) := 4*q*(D+1)
def rootK (q D : ℕ) := 1001 + 2*(rootD q D)*((8*(rootD q D))^8)^2*(2000+4*q*4000^2)
def diagD (q D : ℕ) := 4*q*rootK q D
def testSize (q D : ℕ) := 128*(diagD q D+1) + 4*q*(100*(rootD q D+1))^2+1

/-- Finite dense-path test in any pin-ready subgraph. -/
theorem core_test {q D M a : ℕ} (ready : PinReady Γ G) (deg : ∀ x, (N Γ x).card ≤ M)
    (trim : M^2 ≤ D*Fintype.card V) (size : testSize q D ≤ Fintype.card V)
    (scale : softConst (diagD q D) D * (1+M+a^2) < Fintype.card V)
    (many : (Fintype.card V)^2 ≤ 2*q*(paths Γ G a).card) : Nonempty (H.Copy G) := by
  let n := Fintype.card V
  let d := rootD q D
  let k := rootK q D
  have ns : 128*(diagD q D+1) ≤ n := by change 128*(diagD q D+1)+_+1 ≤ n at size; omega
  have ns' : 4*q*(100*(d+1))^2 < n := by change _+4*q*(100*(d+1))^2+1 ≤ n at size; omega
  by_cases hd : n^2 ≤ (diagD q D)*(pairs (Diag Γ G a) univ univ).card
  · exact dispersed ready deg trim ns hd scale
  let cnt (x : V) := (pairs (High Γ k) (N Γ x) (N Γ x)).card
  have pd := path_dichotomy Γ G a k
  have lo : n^2 < 4*q*(∑ v, cnt v) := by
    change n^2 ≤ 2*q*_ at many; change ¬ n^2 ≤ 4*q*k*_ at hd
    change _ ≤ _ + ∑ v, cnt v at pd
    nlinarith only [lt_of_not_ge hd,many,Nat.mul_le_mul_left (4*q) pd]
  have avg : (∑ _v : V, n) < ∑ v, 4*q*cnt v := by simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← mul_sum,sq,n] using lo
  obtain ⟨v,_,vhi⟩ := exists_lt_of_sum_lt avg
  let A := N Γ v
  have cap : cnt v ≤ A.card^2 := (card_le_card (show pairs (High Γ k) A A ⊆ A ×ˢ A by intro z h; simp only [pairs,mem_filter] at h; exact h.1)).trans_eq (by simp [sq])
  have order : n ≤ 4*q*A.card^2 := vhi.le.trans (Nat.mul_le_mul_left _ cap)
  have rootsize : 100*(d+1) ≤ A.card := by
    by_contra! h; have := Nat.mul_le_mul_left (4*q) (Nat.pow_le_pow_left h.le 2); omega
  have dens : A.card^2 ≤ d*cnt v := calc
    _ ≤ D*n := (Nat.pow_le_pow_left (deg v) 2).trans trim
    _ ≤ D*(4*q*(cnt v)) := Nat.mul_le_mul_left _ vhi.le
    _ ≤ _ := by dsimp only [d,rootD]; ring_nf; omega
  exact highRoot A ready rootsize order dens (by dsimp only [k,rootK,d]; omega)

private lemma scales {q D C L M a N₀ n : ℕ} (lpos : 0 < L) (Cbound : 4*C ≤ L) (qbound : 10000000*q ≤ L)
    (trim : M^2 ≤ D*n) (size : N₀ + (D+1)*L^2 + 4*L + 1 ≤ n) (soft : L^2*(D+1)*a^2 ≤ n) :
    C*(1+M+a^2) < n ∧ 2*q*(4*(n*M*(2000*a)+n*(1000^2*M))) ≤ n^2 := by
  have npos : 0 < n := by omega
  have nM : L*M < n := by
    have small : D*L^2 < n := by rw [add_mul,one_mul] at size; omega
    have le : (L*M)^2 ≤ L^2*(D*n) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ trim
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    exact le.trans_lt ((show L^2*(D*n) = D*L^2*n by ring) ▸ (show D*L^2*n < n^2 by simpa [sq] using Nat.mul_lt_mul_of_pos_right small npos))
  have na : L*a^2 ≤ n := (Nat.mul_le_mul_right _ (by rw [mul_add,mul_one]; nlinarith [Nat.mul_le_mul_left L lpos] : L ≤ L^2*(D+1))).trans soft
  have nMa : L*(M*a) ≤ n := by
    have le := Nat.mul_le_mul trim soft
    have le' : (L*(M*a))^2 ≤ n^2 := Nat.le_of_mul_le_mul_left (c := D+1) (calc
      _ = M^2*(L^2*(D+1)*a^2) := by ring
      _ ≤ (D*n)*n := le
      _ ≤ (D+1)*n^2 := by ring_nf; omega) (by omega)
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp le'
  have sc : C*(1+M+a^2) < n := by
    have le1 := Nat.mul_le_mul_right M Cbound; have le2 := Nat.mul_le_mul_right (a^2) Cbound
    nlinarith only [le1,le2,nM,na,Cbound,size]
  have err : 2*q*(4*(n*M*(2000*a)+n*(1000^2*M))) ≤ n^2 := by
    have qa := (Nat.mul_le_mul_right (M*a) qbound).trans nMa
    have qm := (Nat.mul_le_mul_right M qbound).trans nM.le
    nlinarith only [Nat.mul_le_mul_left n qa,Nat.mul_le_mul_left n qm]
  exact ⟨sc,err⟩

/-- Integer version of uniform soft capture: for a fixed squared degree constant `D`
and reciprocal error `q`, take `n ≥ N₀` and `B*a² ≤ n`. No hypothesis on the rich
graph or on the multiplicity distribution is needed. -/
theorem capture_nat (q D : ℕ) : ∃ B N₀ : ℕ, 0 < B ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V)
    (M a : ℕ), H.Free G → (∀ v, (N G v).card ≤ M) → M^2 ≤ D*Fintype.card V →
    N₀ ≤ Fintype.card V → B*a^2 ≤ Fintype.card V → q*(paths G G a).card < (Fintype.card V)^2 := by
  let C := softConst (diagD q D) D
  let L := 100000000*(q+1)*(D+1)*(C+1)
  refine ⟨L^2*(D+1), testSize q D + (D+1)*L^2 + 4*L + 1, ?_, ?_⟩
  · dsimp only [L]; positivity
  intro W _ G M a free deg trim size soft
  let n := Fintype.card W
  change M^2 ≤ D*n at trim; change _ ≤ n at size soft
  have lpos : 0 < L := by dsimp [L]; positivity
  have Cbound : 4*C ≤ L := by dsimp only [L]; ring_nf; omega
  have qbound : 10000000*q ≤ L := by dsimp only [L]; ring_nf; omega
  obtain ⟨sc,err⟩ := scales lpos Cbound qbound trim size soft
  let Γ := cleaned G
  have ready : PinReady Γ G := cleaned_ready G
  have dΓ (v : W) : (N Γ v).card ≤ M := (card_le_card (show N Γ v ⊆ N G v by intro x h; exact memN.mpr (ready.sub (memN.mp h)))).trans (deg v)
  have loss := clean_loss G a M deg
  change _ ≤ _ + 4*(n*M*(2000*a)+n*(1000^2*M)) at loss
  by_contra! many
  have core : n^2 ≤ 2*q*(paths Γ G a).card := by
    change n^2 ≤ q*(paths G G a).card at many
    change _ ≤ (paths Γ G a).card + _ at loss
    nlinarith only [Nat.mul_le_mul_left (2*q) loss,many,err]
  exact free (core_test ready dΓ trim (by omega : testSize q D ≤ n) sc core)

end
end E713.Capture
