import Submission.ABBASeed
import Submission.ABBALift
import Submission.ABBAGeom
import Submission.ABBAEntropy
import Submission.ABBASeedEst

/-!
# Subpower coloring for symmetric pairs of distinct rational scales

After translating by a seed chosen per point, record one scalar Whitney bin,
a small tuple of labels on each digit, and a Hamming code color. The seed
system ensures that one pair's seed is suitable for both pairs. Exact
affine lifting from this pair's tags and the shell inequality rule out a
nontrivial collision.
-/

namespace Erdos66.ABBA
open Filter Finset

private abbrev Scalars (K P : ℕ) := Fin (2 * (K+1) * (Nat.log 2 P + 1))
private abbrev Steps (B K : ℕ) := Fin (2 * (K+1) * (Nat.log 2 B+1)) × Fin (2 * K.factorial)
private abbrev Code (B K L : ℕ) := Fin (2 ^ L * B ^ (8 * K^2 * L / B))
private abbrev Label (B K L P t : ℕ) := Seed t × Scalars K P × (Fin L → Steps B K) × Code B K L

private theorem card_label {B K L P t : ℕ} : Fintype.card (Label B K L P t) =
    tagCount B L P K (Fintype.card (Seed t)) := by
  simp only [Label, Scalars, Steps, Code, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, tagCount, mul_assoc]

private def step {B K : ℕ} (x : Fin B) : Steps B K :=
  (bin (K+1) B x, ⟨x.val % (2 * K.factorial), Nat.mod_lt _ (by positivity)⟩)

private def scal {P K : ℕ} [NeZero P] (x : ZMod P) : Scalars K P :=
  bin (K+1) P ⟨x.val, ZMod.val_lt x⟩

/-- At a good reference seed, internally equal tags on the first chord force its endpoints
to coincide. Tags of the opposite chord are not needed. -/
private theorem force_first {B L P K u v : ℕ} [Fact P.Prime]
    (hB : 2 ≤ B) (hp : P ≤ B^L) (hU : 0 < u) (hUk : u ≤ K) (hV : 0 < v) (hVk : v ≤ K)
    (huv : u ≠ v) (hP : 2*K < P) (μ : ℝ) (ec : (Fin L → Fin B) → Code B K L)
    (hec : ∀ X Y, ec X = ec Y → hammingDist X Y ≤ 8 * K^2 * L / B → X = Y)
    (x y z w : ZMod P) (hs : x+y=z+w) (hd : (u:ZMod P)*(x-y) = -((v:ZMod P)*(z-w)))
    (hsc : scal (K := K) x = scal y)
    (hst : ∀ j, step (K := K) (word B L P hB hp x j) = step (word B L P hB hp y j))
    (heq : ec (word B L P hB hp x) = ec (word B L P hB hp y))
    (h1 : |radius (word B L P hB hp x) - μ| ≤ (L:ℝ)/B)
    (h2 : |radius (word B L P hB hp y) - μ| ≤ (L:ℝ)/B)
    (h3 : |radius (word B L P hB hp z) - μ| ≤ (L:ℝ)/B)
    (h4 : |radius (word B L P hB hp w) - μ| ≤ (L:ℝ)/B) : x=y := by
  have lift := onePairLift B L P K u v hB hp (hU.trans_le hUk) hU hUk hV hVk hP x y z w hs hd
    hsc (fun j => congrArg Prod.fst (hst j)) (fun j => congrArg (fun a : Steps B K => a.2.val) (hst j))
  exact word_injective hB hp <| hec _ _ heq (shell_hamming_le (by omega) hVk huv lift h1 h2 h3 h4)

/-- For each height bound and positive exponent, a single subpower coloring rules out
all nonconstant equal-color chords at distinct positive rational scales of that height. -/
theorem exists_coloring (K : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ P : ℕ in atTop, ∀ [Fact P.Prime], ∃ H : ℕ, ∃ f : ZMod P → Fin H,
      (H : ℝ) ≤ (P : ℝ)^δ ∧ ∀ u v : ℕ, 0 < u → u ≤ K → 0 < v → v ≤ K → u ≠ v →
      ∀ x y z w : ZMod P, x+y=z+w → (u:ZMod P)*(x-y)=-((v:ZMod P)*(z-w)) →
      f x=f y → f z=f w → x=y := by
  classical
  obtain ⟨B,hB,hent⟩ := exists_base_tagCount_le K δ hδ
  obtain ⟨t,_,hest⟩ := exists_seed_exponent B hB
  let M := Fintype.card (Seed t)
  filter_upwards [hest M, hent M, eventually_gt_atTop (2*K)] with P hBad hsmall hP
  intro hprime
  let L := Nat.log B P+1
  have hp : P ≤ B^L := (Nat.lt_pow_succ_log_self hB P).le
  obtain ⟨μ,hμ⟩ := hBad hp
  let X := word B L P hB hp
  let bad := univ.filter (fun a : ZMod P => (L:ℝ)/B < |radius (X a)-μ|)
  have hup : M^t * Fintype.card (ZMod P) * bad.card^t < Fintype.card (ZMod P)^t := by
    simpa only [ZMod.card] using hμ
  obtain ⟨τ, hτ⟩ := exists_translates (J:=Seed t) bad t hup
  let D := fun a : ZMod P => univ.filter (fun j : Seed t => a + τ j ∈ bad)
  obtain ⟨i,hi⟩ := choose_seed_labels D (fun a => (hτ a).le)
  have good {a : ZMod P} {j : Seed t} (ha : j ∉ D a) : |radius (X (a + τ j)) - μ| ≤ (L:ℝ)/B := by
    simpa only [D, bad, mem_filter, mem_univ, true_and, not_lt] using ha
  obtain ⟨ec, hec⟩ := exists_ecc_coloring B L (8 * K^2 * L / B) hB
  let sh := fun a : ZMod P => a + τ (i a)
  let A := Label B K L P t
  let tag : ZMod P → A := fun a => (i a, scal (sh a), (fun j => step (X (sh a) j)), ec (X (sh a)))
  refine ⟨Fintype.card A, fun a => Fintype.equivFin A (tag a), ?_, ?_⟩
  · rw [show Fintype.card A = tagCount B L P K M from card_label]
    exact hsmall
  intro u v hu huk hv hvk hne a b c d hsum hdiff hab hcd
  replace hab := (Fintype.equivFin A).injective hab
  replace hcd := (Fintype.equivFin A).injective hcd
  have hiab : i a = i b := congrArg Prod.fst hab
  have hicd : i c = i d := congrArg Prod.fst hcd
  have hf : ∀ {u v : ℕ} (hu : 0 < u) (huk : u ≤ K) (hv : 0 < v) (hvk : v ≤ K) (hne : u ≠ v)
    {a b c d : ZMod P}, a+b=c+d → (u:ZMod P)*(a-b)=-((v:ZMod P)*(c-d)) → tag a = tag b →
    (i a ∉ D a ∧ i a ∉ D b ∧ i a ∉ D c ∧ i a ∉ D d) → a=b := by
    intro u v hu huk hv hvk hne a b c d hs hw e h
    have e₀ : i a = i b := congrArg Prod.fst e
    have e₁ : scal (K:=K) (sh a) = scal (sh b) := congrArg (fun t : A => t.2.1) e
    have e₂ : (fun j => step (K:=K) (X (sh a) j)) = (fun j => step (X (sh b) j)) :=
      congrArg (fun t : A => t.2.2.1) e
    have e₃ : ec (X (sh a)) = ec (X (sh b)) := congrArg (fun t : A => t.2.2.2) e
    have eb : sh b = b + τ (i a) := by rw [show sh b = b + τ (i b) from rfl, ← e₀]
    rw [eb] at e₁ e₂ e₃
    exact add_right_cancel <| force_first hB hp hu huk hv hvk hne hP μ ec hec
      (a+τ (i a)) (b+τ (i a)) (c+τ (i a)) (d+τ (i a)) (by linear_combination hs) (by simpa using hw)
      e₁ (congrFun e₂) e₃ (good h.1) (good h.2.1) (good h.2.2.1) (good h.2.2.2)
  rcases hi a b c d hiab hicd with h|h
  · exact hf hu huk hv hvk hne hsum hdiff hab h
  · have e := hf hv hvk hu huk hne.symm hsum.symm (eq_neg_of_add_eq_zero_left (by rw [add_comm, hdiff, neg_add_cancel])) hcd h
    rw [e, sub_self, mul_zero, neg_zero] at hdiff
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp hdiff).resolve_left
    intro hz
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (by omega : u < P), ZMod.val_zero] at hval
    omega

end Erdos66.ABBA
