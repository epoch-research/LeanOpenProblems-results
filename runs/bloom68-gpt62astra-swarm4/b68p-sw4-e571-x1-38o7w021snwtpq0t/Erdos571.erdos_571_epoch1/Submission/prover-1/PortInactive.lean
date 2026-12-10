import Submission.PortForce
import Submission.PortPathCount
import Submission.PortLowerCount
import Submission.PortScale

/-!
# Forcing a port system in the absence of abundant rich paths

Choose one certified obstruction per proper mask of a region. In a host without the target
bundle, path smallness and the induction hypothesis on the arms make each obstruction scarce.
After fixing a common ampleness cutoff, the root and obstruction terms together contradict the
lower bound on placements in a dense edge restriction. Only the pieces need finite label sets.
-/

namespace Erdos571.Port

open Filter Finset SimpleGraph

universe u

variable {X : Type u} {T : SimpleGraph X} {s : X → Bool} {k : ℕ} {region : Part X → Prop}

private abbrev Certified (T : SimpleGraph X) (s : X → Bool) (k : ℕ) (region : Part X → Prop)
    (B Q : Part X) : Prop :=
  (∃ j, 2 ≤ j ∧ j ≤ k ∧ Nonempty (PathCert T Q j)) ∨ Nonempty (CutCert T s region B Q)

/-- Choose over the proper masks, not over all parts of the ambient label type. -/
private theorem System.exposure_family (sys : System T s k region) {B : Part X} (hB : region B) :
    ∃ fam : Finset (Part X), ExposesOn B fam ∧ ∀ Q ∈ fam,
      Q.verts ⊆ B.verts ∧ Q.verts.Nonempty ∧ Certified T s k region B Q := by
  classical
  let masks := B.verts.powerset.filter fun M ↦ B.verts ∩ B.roots ⊂ M ∧ M ⊂ B.verts
  have hm (M : masks) : B.verts ∩ B.roots ⊂ M.val ∧ M.val ⊂ B.verts :=
    (mem_filter.mp M.prop).2
  choose q sub ne pins cert using fun M : masks ↦ sys.expose B hB M.val (hm M).1 (hm M).2
  refine ⟨masks.attach.image q, ?_, ?_⟩
  · intro M hr hM
    let m : masks := ⟨M, mem_filter.mpr ⟨mem_powerset.mpr hM.le, hr, hM⟩⟩
    exact ⟨q m, mem_image.mpr ⟨m, mem_attach _ _, rfl⟩, pins m⟩
  · intro Q hQ
    obtain ⟨m, _, rfl⟩ := mem_image.mp hQ
    exact ⟨sub m, ne m, cert m⟩

private theorem subhost_degree {S : HostSeq} (hb : S.Bounded) {i : ℕ}
    {H : SimpleGraph (Fin (S.n i))} (hHG : H ≤ S.G i) :
    open Classical in ∀ v, H.degree v ≤ S.D i := by
  classical
  exact fun v ↦ (degree_le_of_le (v := v) hHG).trans (hb i v)

/-- Scarcity holds in every bundle-free restriction, whether or not that restriction is dense. -/
private def ScarceFrom (S : HostSeq) (T : SimpleGraph X) (s : X → Bool) (B Q : Part X)
    (t P A₀ i : ℕ) : Prop := open Classical in
  ∀ H : SimpleGraph (Fin (S.n i)), H ≤ S.G i → ¬ Nonempty (Bundle T B H s (S.color i) t) →
    ∀ A, A₀ ≤ A → P * #{f : Placement T Q H s (S.color i) | Ample A f} <
      S.n i * S.D i ^ (Q.verts.card - 1)

private theorem scarce_of_certified (sys : System T s k region) (S : HostSeq) (hb : S.Bounded)
    (hn : ∀ i, 0 < S.n i) (hd : Tendsto S.D atTop atTop) (hp : PathSmall S k)
    {B Q : Part X} (ih : ∀ R : Part X, R.verts.card < B.verts.card → region R → Forces S T s R)
    (cert : Certified T s k region B Q) (t P : ℕ) (hP : 0 < P) :
    ∃ A₀ : ℕ, ∀ᶠ i in atTop, ScarceFrom S T s B Q t P A₀ i := by
  classical
  rcases cert with path | cutCert
  · obtain ⟨j, h₂, hk, ⟨p⟩⟩ := path
    obtain ⟨b, hsmall⟩ := hp j h₂ hk P
    have he : j + 1 = Q.verts.card := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr p.seq
    have hj : Q.verts.card - 1 = j := by omega
    refine ⟨b + 1, ?_⟩
    filter_upwards [hsmall] with i hi
    intro H hHG _ A hA
    rw [hj]
    have hcount := p.count_le (s := s) (c := S.color i) hHG (show b < A from hA)
    simp only [← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hcount ⊢
    exact (Nat.mul_le_mul_left P hcount).trans_lt hi
  · obtain ⟨C⟩ := cutCert
    obtain ⟨M, U, A₀, d₀, _, hU, force⟩ := Join.force.{u,0} C.glue C.core_conn C.fixed_conn
      (fun a ↦ sys.noiso _ (C.arms a)) P t hP
    have arms (a : Fin C.ports) := ih _ (C.smaller a) (C.arms a) M U hU
    refine ⟨A₀, ?_⟩
    filter_upwards [eventually_all.mpr arms, hd.eventually_ge_atTop d₀] with i hbranches hd₀
    intro H hHG hfree A hA
    have : Nonempty (Fin (S.n i)) := ⟨⟨0, hn i⟩⟩
    apply lt_of_not_ge
    intro habund
    apply hfree
    refine force H (S.color i) (S.D i) A (fun _ _ he ↦ S.proper i _ _ (hHG he))
      (subhost_degree hb hHG) hd₀ hA ?_ ?_
    · intro a H' hle hedges
      apply hbranches a H' (hle.trans hHG)
      simpa only [Fintype.card_fin] using hedges
    · simp only [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_fin] at habund ⊢
      exact habund

/-- Lift the bounds for individual pieces to a bound on their total extension count. The extra
`1` in the family denominator allows cancellation even when the family is empty. -/
private theorem sum_of_scarce {B : Part X} (fam : Finset (Part X))
    (sub : ∀ Q ∈ fam, Q.verts ⊆ B.verts) (ne : ∀ Q ∈ fam, Q.verts.Nonempty)
    (n d L : ℕ) (amp : Part X → ℕ)
    (small : ∀ Q ∈ fam, L * (fam.card + 1) * amp Q ≤ n * d ^ (Q.verts.card - 1)) :
    L * (∑ Q ∈ fam, d ^ (B.verts.card - Q.verts.card) * amp Q) ≤ n * d ^ (B.verts.card - 1) := by
  let weight (Q : Part X) := d ^ (B.verts.card - Q.verts.card) * amp Q
  have term (Q : Part X) (hQ : Q ∈ fam) :
      L * (fam.card + 1) * weight Q ≤ n * d ^ (B.verts.card - 1) := by
    have he : (B.verts.card - Q.verts.card) + (Q.verts.card - 1) = B.verts.card - 1 := by
      have := card_le_card (sub Q hQ)
      have := (ne Q hQ).card_pos
      omega
    calc
      _ = d ^ (B.verts.card - Q.verts.card) * (L * (fam.card + 1) * amp Q) := by
        dsimp only [weight]; ac_rfl
      _ ≤ d ^ (B.verts.card - Q.verts.card) * (n * d ^ (Q.verts.card - 1)) :=
        Nat.mul_le_mul_left _ (small Q hQ)
      _ = _ := by rw [Nat.mul_left_comm, ← pow_add, he]
  change L * (∑ Q ∈ fam, weight Q) ≤ _
  apply Nat.le_of_mul_le_mul_left (c := fam.card + 1) ?_ (Nat.succ_pos _)
  calc
    _ = (L * (fam.card + 1)) * (∑ Q ∈ fam, weight Q) := by ac_rfl
    _ = ∑ Q ∈ fam, L * (fam.card + 1) * weight Q := mul_sum ..
    _ ≤ ∑ _Q ∈ fam, n * d ^ (B.verts.card - 1) := sum_le_sum term
    _ = fam.card * (n * d ^ (B.verts.card - 1)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- A certified system forces every region in a bounded host sequence with growing degree
scale, negligible rich paths through length `k`, and root growth on the regions. -/
theorem System.forces (sys : System T s k region) (S : HostSeq)
    (hb : S.Bounded) (hn : ∀ i, 0 < S.n i) (hd : Tendsto S.D atTop atTop)
    (hp : PathSmall S k) (hg : ∀ B, region B → RootGrowth S B)
    {B : Part X} (hB : region B) : Forces S T s B := by
  classical
  induction hm : B.verts.card using Nat.strong_induction_on generalizing B with
  | _ m ih =>
    have smaller (R : Part X) (hlt : R.verts.card < B.verts.card) (hR : region R) :
        Forces S T s R := ih _ (hlt.trans_le hm.le) hR rfl
    obtain ⟨fam, hobs, hcert⟩ := sys.exposure_family hB
    have sub (Q : Part X) (hQ : Q ∈ fam) := (hcert Q hQ).1
    have ne (Q : Part X) (hQ : Q ∈ fam) := (hcert Q hQ).2.1
    intro t q hq
    have tree := sys.tree B hB
    obtain ⟨Λ, D₀, hΛ, _, lower⟩ := exists_card_placements_lower.{u,0} tree sys.proper q hq
    let P := 2 * Λ * (fam.card + 1)
    have hP : 0 < P := by dsimp only [P]; positivity
    choose cutoff hcut using fun Q : fam ↦ scarce_of_certified sys S hb hn hd hp smaller
      (hcert Q Q.prop).2.2 t P hP
    let A := fam.attach.sup cutoff
    have hA (Q : fam) : cutoff Q ≤ A := le_sup (mem_attach _ _)
    obtain ⟨N, upper⟩ := bound_placements.{u,0} T B fam sub hobs tree.connected ne A t
    filter_upwards [eventually_all.mpr hcut, hd.eventually_ge_atTop D₀, hg B hB (2 * Λ * N)]
      with i hcuts hlarge hgrowth
    intro H hHG hdense
    by_contra hfree
    have hdeg := subhost_degree hb hHG
    have hc : ∀ ⦃v w⦄, H.Adj v w → S.color i v ≠ S.color i w := fun _ _ he ↦ S.proper i _ _ (hHG he)
    have hlow := lower (Fin (S.n i)) H (S.color i) (S.D i) hc hdeg hlarge
      (by simpa only [Fintype.card_fin] using hdense)
    have hupp := upper s (S.color i) H (S.D i) hdeg hfree
    -- Normalize counts to `Nat.card` so they are independent of the chosen finite instances.
    simp only [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_fin] at hlow hupp
    let amp (Q : Part X) := Nat.card {f : Placement T Q H s (S.color i) // Ample A f}
    let mass := S.n i * S.D i ^ (B.verts.card - 1)
    let root := N * S.n i ^ (B.verts ∩ B.roots).card
    let lifts := ∑ Q ∈ fam, S.D i ^ (B.verts.card - Q.verts.card) * amp Q
    have hcount : mass ≤ Λ * (root + lifts) := hlow.trans (Nat.mul_le_mul_left Λ hupp)
    have hroot : (2 * Λ) * root < mass := by
      simpa only [root, mass, ← Nat.mul_assoc] using hgrowth
    have hlifts : (2 * Λ) * lifts ≤ mass := by
      apply sum_of_scarce fam sub ne (S.n i) (S.D i) (2 * Λ) amp
      intro Q hQ
      let q' : fam := ⟨Q, hQ⟩
      have h := hcuts q' H hHG hfree A (hA q')
      simpa only [← Fintype.card_subtype, ← Nat.card_eq_fintype_card] using h.le
    have hboth := Nat.mul_le_mul_left 2 hcount
    rw [two_mul mass, ← Nat.mul_assoc, Nat.mul_add] at hboth
    exact (not_lt_of_ge hboth) (add_lt_add_of_lt_of_le hroot hlifts)

end Erdos571.Port
