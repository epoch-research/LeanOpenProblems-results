import Submission.LocusRank22
import Submission.TwinReflect16

/-! # Polynomial relations at the reflected twin endpoint

The sampled field need not be algebraic or normal over the field of the three pins.
Only the coordinates of the two lens sites are lifted to an algebraic closure.
-/

namespace Erdos104.PairedRank

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- Read a based point as a pair in the actual intermediate field. -/
def ptIn (F : IntermediateField k E) {p : Pt E} (hp : Based F p) : Pt F :=
  (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)

/-- The split lens discriminant, taken in `F` (not its image in `E`). -/
noncomputable def discAt (F : IntermediateField k E) {a c : Pt E} (ha : Based F a) (hc : Based F c) : F :=
  TwinReflect.disc (ptIn F ha) (ptIn F hc)

@[simp] theorem coe_discAt (F : IntermediateField k E) {a c : Pt E} (ha : Based F a) (hc : Based F c) :
    (discAt F ha hc : E) = TwinReflect.disc a c :=
  (TwinReflect.mapPt_disc (L := E) (ptIn F ha) (ptIn F hc)).symm

private def imagePt {X Y : Type*} (f : X → Y) (p : Pt X) : Pt Y := (f p.1, f p.2)

section Transport
variable {F H L : Type*} [Field F] [Field H] [Field L] [Algebra F H] [Algebra F L]
open TwinReflect (inc mapPt)

private theorem image_base (j : H →ₐ[F] L) (a : Pt F) :
    imagePt j (mapPt F a) = mapPt F a := Prod.ext (j.commutes _) (j.commutes _)

private theorem inc_image_iff (j : H →ₐ[F] L) (p q : Pt H) :
    inc (imagePt j p) (imagePt j q) ↔ inc p q := by
  change (j p.1 - j q.1) * (j p.2 - j q.2) = 1 ↔ _
  rw [← map_sub, ← map_sub, ← map_mul, ← map_one j]
  exact j.injective.eq_iff

private theorem aeval_image (j : H →ₐ[F] L) (p : Pt H) (P : MvPolynomial (Fin 2) F) :
    MvPolynomial.aeval (coords (imagePt j p)) P = j (MvPolynomial.aeval (coords p) P) := by
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun v : Fin 2 → L ↦ MvPolynomial.aeval v P)
  funext i
  fin_cases i <;> rfl

private theorem flags_image_iff (j : H →ₐ[F] L) (p q : Pt H) :
    Flags F (imagePt j p) (imagePt j q) ↔ Flags F p q := by
  simp only [Flags, aeval_image, map_eq_zero_iff j j.injective]

private theorem flags_to_image (j : H →ₐ[F] H) (b : Pt H) : Flags F b (imagePt j b) := by
  intro P hp
  rw [aeval_image, hp, map_zero]

end Transport

open TwinReflect (inc mapPt) in
private theorem flags_of_two_lenses {F : Type*} [Field F] [Algebra F E] [CharZero F]
    (a c d : Pt F) (q r : Pt E) (hq : AlgPoint F q) (hr : AlgPoint F r)
    (qa : inc q (mapPt F a)) (qc : inc q (mapPt F c))
    (ra : inc r (mapPt F a)) (rd : inc r (mapPt F d))
    (hns : ¬ IsSquare (TwinReflect.disc a c)) (hnr : ¬ IsSquare (TwinReflect.disc a d)) :
    let b := q + r - mapPt F a
    Flags F b (rflPt (mapPt F (c + d)) b) := by
  let H := algebraicClosure F E
  let j : H →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let site (p : Pt E) (hp : AlgPoint F p) : Pt H :=
    (⟨_, mem_algebraicClosure_iff.mpr hp.1⟩, ⟨_, mem_algebraicClosure_iff.mpr hp.2⟩)
  let q' := site q hq
  let r' := site r hr
  let b' := q' + r' - mapPt F a
  let t' := rflPt (mapPt F (c + d)) b'
  have hit (v : Pt H) (u : Pt F) (hv : inc (imagePt H.val v) (mapPt F u)) :
      inc (imagePt j v) (mapPt F u) := by
    rw [← image_base j, inc_image_iff, ← inc_image_iff H.val, image_base]
    exact hv
  obtain ⟨σ, flip⟩ := TwinReflect.simultaneous_lens_reflection a c d (imagePt j q') (imagePt j r')
    (hit q' a qa) (hit q' c qc) (hit r' a ra) (hit r' d rd) hns hnr
  obtain ⟨hx, hy⟩ := flip (imagePt j b') (by
    apply Prod.ext <;> simp [imagePt, b', mapPt])
  have flipped : imagePt σ.toAlgHom (imagePt j b') = imagePt j t' := by
    apply Prod.ext
    · change σ ((imagePt j b').1) = j (algebraMap F H (c.1 + d.1) - b'.1)
      rw [hx, map_sub, j.commutes]; rfl
    · change σ ((imagePt j b').2) = j (algebraMap F H (c.2 + d.2) - b'.2)
      rw [hy, map_sub, j.commutes]; rfl
  change Flags F (imagePt H.val b') (imagePt H.val t')
  rw [flags_image_iff, ← flags_image_iff j, ← flipped]
  exact flags_to_image σ.toAlgHom (imagePt j b')

/-- Under the two nonsquare hypotheses in the pin field, every `k`-polynomial
vanishing at `b` also vanishes at `c + d - b`, in the original sample field `E`. -/
theorem Twin.flags_b_of_nonsquare [CharZero k] (m : Twin E) (F : IntermediateField k E)
    (ha : Based F m.a) (hc : Based F m.c) (hd : Based F m.d)
    (hns : ¬ IsSquare (discAt F ha hc)) (hnr : ¬ IsSquare (discAt F ha hd)) :
    Flags k m.b (rflPt (m.c + m.d) m.b) := by
  let : CharZero F := Algebra.charZero_of_charZero k F
  have qalg := lens_algebraic (based_alg ha) (based_alg hc) m.ac m.aq m.cq
  have ralg := lens_algebraic (based_alg ha) (based_alg hd) m.ad m.ar m.dr
  have h := flags_of_two_lenses (ptIn F ha) (ptIn F hc) (ptIn F hd) m.q m.r qalg ralg
    ((SplitMotion.sqLen_comm m.q m.a).trans m.aq) ((SplitMotion.sqLen_comm m.q m.c).trans m.cq)
    ((SplitMotion.sqLen_comm m.r m.a).trans m.ar) ((SplitMotion.sqLen_comm m.r m.d).trans m.dr) hns hnr
  have hb : m.q + m.r - m.a = m.b := Prod.ext
    (by change m.q.1 + m.r.1 - m.a.1 = m.b.1; rw [m.sum_fst]; ring)
    (by change m.q.2 + m.r.2 - m.a.2 = m.b.2; rw [m.sum_snd]; ring)
  change Flags F (m.q + m.r - m.a) (rflPt (m.c + m.d) (m.q + m.r - m.a)) at h
  rw [hb] at h
  intro P hp
  simpa only [MvPolynomial.aeval_map_algebraMap] using
    h (MvPolynomial.map (algebraMap k F) P) (by simpa only [MvPolynomial.aeval_map_algebraMap] using hp)

/-- The same conclusion with the endpoint roles swapped, using the two proper `b` lenses. -/
theorem Twin.flags_a_of_nonsquare [CharZero k] (m : Twin E) (F : IntermediateField k E)
    (hbc : m.b ≠ m.c) (hbd : m.b ≠ m.d) (hb : Based F m.b) (hc : Based F m.c) (hd : Based F m.d)
    (hns : ¬ IsSquare (discAt F hb hc)) (hnr : ¬ IsSquare (discAt F hb hd)) :
    Flags k m.a (rflPt (m.c + m.d) m.a) := by
  let n : Twin E := ⟨m.b, m.a, m.c, m.d, m.q, m.r, m.qr, m.ab.symm, hbc, hbd,
    m.bq, m.aq, m.cq, m.br, m.ar, m.dr⟩
  exact n.flags_b_of_nonsquare F hb hc hd hns hnr

end Erdos104.PairedRank
