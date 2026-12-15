import Submission.Alteration
import Submission.MultiplicationEnergy
import Mathlib

/-! Four-root collisions inject into a multiplication-table energy. -/
namespace Erdos773FourCounting

open Erdos773Alteration

structure Quad (N : ℕ) where
  a : Fin N
  b : Fin N
  c : Fin N
  d : Fin N
  deriving DecidableEq

def Quad.distinct {N : ℕ} (q : Quad N) : Prop :=
  q.a ≠ q.b ∧ q.a ≠ q.c ∧ q.a ≠ q.d ∧
    q.b ≠ q.c ∧ q.b ≠ q.d ∧ q.c ≠ q.d

def Quad.oriented {N : ℕ} (q : Quad N) : Prop := q.c < q.a ∧ q.b < q.d

def Quad.supported {N : ℕ} (e : Finset (Fin N)) (q : Quad N) : Prop :=
  q.a ∈ e ∧ q.b ∈ e ∧ q.c ∈ e ∧ q.d ∈ e

def Good {N : ℕ} (e : Finset (Fin N)) (q : Quad N) : Prop :=
  q.supported e ∧ q.distinct ∧ q.oriented ∧
    squareVal N q.a + squareVal N q.b = squareVal N q.c + squareVal N q.d

theorem squareVal_strictMono (N : ℕ) : StrictMono (squareVal N) := by
  intro i j hij
  dsimp [squareVal]
  apply Nat.pow_lt_pow_left ?_ (by decide : (2 : ℕ) ≠ 0)
  have hij' : i.val < j.val := hij
  omega

/-- Every true 4-support has an orientation with a>c and d>b. -/
theorem exists_good (N : ℕ) (e : Finset (Fin N)) (he : e ∈ collision4 (squareVal N)) :
    ∃ q : Quad N, Good e q := by
  classical
  unfold collision4 at he
  simp only [Finset.mem_filter] at he
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, heq⟩ := he.2
  have hmono := squareVal_strictMono N
  rcases lt_or_gt_of_ne hac with hac' | hca'
  · have hdb : d < b := by
      by_contra hn
      have hle : b ≤ d := le_of_not_gt hn
      have hvals := hmono.monotone hle
      have hvals' := hmono hac'
      omega
    refine ⟨⟨c, d, a, b⟩, ?_⟩
    exact ⟨⟨hc, hd, ha, hb⟩,
      ⟨hcd, hac.symm, hbc.symm, had.symm, hbd.symm, hab⟩,
      ⟨hac', hdb⟩, heq.symm⟩
  · have hbdlt : b < d := by
      by_contra hn
      have hle : d ≤ b := le_of_not_gt hn
      have hvals := hmono.monotone hle
      have hvals' := hmono hca'
      omega
    exact ⟨⟨a, b, c, d⟩, ⟨⟨ha, hb, hc, hd⟩,
      ⟨hab, hac, had, hbc, hbd, hcd⟩, ⟨hca', hbdlt⟩, heq⟩⟩

/-- Difference/sum factors attached to an oriented 4-root collision. -/
def Quad.factors {N : ℕ} (q : Quad N) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((q.a.val - q.c.val, q.d.val - q.b.val),
    (q.a.val + q.c.val + 2, q.d.val + q.b.val + 2))

/-- The factors reconstruct all four roots. -/
theorem factors_injective_of_oriented {N : ℕ} (p q : Quad N)
    (hp : p.oriented) (hq : q.oriented) (h : p.factors = q.factors) : p = q := by
  cases p with | mk a b c d =>
  cases q with | mk a' b' c' d' =>
  simp only [Quad.oriented] at hp hq
  change c.val < a.val ∧ b.val < d.val at hp
  change c'.val < a'.val ∧ b'.val < d'.val at hq
  simp only [Quad.factors, Prod.mk.injEq] at h
  have ha : a = a' := by apply Fin.ext; omega
  have hb : b = b' := by apply Fin.ext; omega
  have hc : c = c' := by apply Fin.ext; omega
  have hd : d = d' := by apply Fin.ext; omega
  subst a'; subst b'; subst c'; subst d'
  rfl

/-- The finite multiplication-table relation used in the four-edge bound. -/
def table (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (((Finset.Icc 1 N).product (Finset.Icc 1 N)).product
    ((Finset.Icc 1 (2 * N)).product (Finset.Icc 1 (2 * N)))).filter
      fun z => z.1.1 * z.2.1 = z.1.2 * z.2.2

/-- Every oriented collision maps into the multiplication table. -/
theorem good_factors_mem {N : ℕ} {e : Finset (Fin N)} (q : Quad N) (hq : Good e q) :
    q.factors ∈ table N := by
  rcases q with ⟨a, b, c, d⟩
  obtain ⟨hs, hdis, hor, heq⟩ := hq
  have hca : c.val < a.val := hor.1
  have hbd : b.val < d.val := hor.2
  have haN := a.isLt
  have hbN := b.isLt
  have hcN := c.isLt
  have hdN := d.isLt
  have hsub1 : a.val - c.val + c.val = a.val := Nat.sub_add_cancel hca.le
  have hsub2 : d.val - b.val + b.val = d.val := Nat.sub_add_cancel hbd.le
  have hmul1 := congrArg (fun z : ℕ => z * (a.val + c.val + 2)) hsub1
  have hmul2 := congrArg (fun z : ℕ => z * (d.val + b.val + 2)) hsub2
  have hfac : (a.val - c.val) * (a.val + c.val + 2) =
      (d.val - b.val) * (d.val + b.val + 2) := by
    dsimp [squareVal] at heq
    nlinarith [hmul1, hmul2]
  unfold table
  dsimp only [Quad.factors]
  apply Finset.mem_filter.mpr
  refine ⟨?_, hfac⟩
  apply Finset.mem_product.mpr
  constructor
  · apply Finset.mem_product.mpr
    constructor <;> apply Finset.mem_Icc.mpr <;> constructor <;>
      dsimp only [Prod.fst, Prod.snd] <;> omega
  · apply Finset.mem_product.mpr
    constructor <;> apply Finset.mem_Icc.mpr <;> constructor <;>
      dsimp only [Prod.fst, Prod.snd] <;> omega

/-- A good quadruple lists the entire four-element edge. -/
theorem good_support_eq {N : ℕ} {e : Finset (Fin N)} (he : e ∈ collision4 (squareVal N))
    (q : Quad N) (hq : Good e q) : e = {q.a, q.b, q.c, q.d} := by
  have hcard : e.card = 4 := collision4_uniform _ e he
  have hS := hq.1
  have hD := hq.2.1
  have hsub : ({q.a, q.b, q.c, q.d} : Finset (Fin N)) ⊆ e := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hS.1
    · exact hS.2.1
    · exact hS.2.2.1
    · exact hS.2.2.2
  have h4 : ({q.a, q.b, q.c, q.d} : Finset (Fin N)).card = 4 :=
    Finset.card_eq_four.mpr ⟨q.a, q.b, q.c, q.d,
      hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2, rfl⟩
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Four-root collision supports inject into the multiplication table. -/
theorem collision4_card_le_table (N : ℕ) : (collision4 (squareVal N)).card ≤ (table N).card := by
  classical
  let H := collision4 (squareVal N)
  let getQ (e : {e // e ∈ H}) : Quad N := Classical.choose (exists_good N e.val e.property)
  have hQ (e : {e // e ∈ H}) : Good e.val (getQ e) :=
    Classical.choose_spec (exists_good N e.val e.property)
  let f (e : {e // e ∈ H}) := (getQ e).factors
  have hmap : Set.MapsTo f (H.attach : Set {e // e ∈ H}) (table N : Set _) := by
    intro e he
    exact good_factors_mem (getQ e) (hQ e)
  have hinj : Function.Injective f := by
    intro e e' heq
    have hqe : getQ e = getQ e' := factors_injective_of_oriented (getQ e) (getQ e')
      (hQ e).2.2.1 (hQ e').2.2.1 heq
    apply Subtype.ext
    calc
      e.val = {(getQ e).a, (getQ e).b, (getQ e).c, (getQ e).d} :=
        good_support_eq e.property (getQ e) (hQ e)
      _ = {(getQ e').a, (getQ e').b, (getQ e').c, (getQ e').d} := by rw [hqe]
      _ = e'.val := (good_support_eq e'.property (getQ e') (hQ e')).symm
  have hbound := Finset.card_le_card_of_injOn f hmap hinj.injOn
  simpa only [Finset.card_attach] using hbound

/-- This multiplication table is Mathlib's multiplicative energy. -/
theorem table_card_eq_energy (N : ℕ) :
    (table N).card = Finset.mulEnergy (Finset.Icc 1 N) (Finset.Icc 1 (2 * N)) := by
  rfl

/-- The true four-root collision count is bounded by `4 N²` times the bit length. -/
theorem collision4_card_bound (N : ℕ) (hN : 0 < N) :
    (collision4 (squareVal N)).card ≤ 4 * N ^ 2 * (1 + Nat.log 2 N) := by
  have ht : (table N).card ≤ 4 * N ^ 2 * (1 + Nat.log 2 N) := by
    exact Erdos773Energy.table_square_card_bound N hN
  exact (collision4_card_le_table N).trans ht

/-- An unconditional partial resolution of Erdős 773, for every `epsilon > 1/3`.
    It does not settle the statement at smaller positive epsilon. -/
theorem erdos_773_gt_one_third :
    ∀ ε : ℝ, (1 / 3 : ℝ) < ε → ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (1 - ε) ≤
        (Finset.maxSidonSubsetCard
          (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
  apply Erdos773Alteration.erdos_773_gt_one_third_of_four_count
  exact collision4_card_bound

end Erdos773FourCounting
