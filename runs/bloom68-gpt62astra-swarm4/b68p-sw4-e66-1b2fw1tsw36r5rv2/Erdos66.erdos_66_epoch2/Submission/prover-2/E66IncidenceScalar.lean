import Submission.E66IncidencePhysical

/-! Two common narrow links in an unchanged compound are independent *equations*
(no probabilistic independence is used). Count each on its own narrow carry chart. -/
noncomputable section
namespace E66Incidence
open E66PhysicalGraph E66Layout E66PhysicalGraph.Comparison
open scoped Classical
set_option backward.isDefEq.respectTransparency false

abbrev readings (e : Link) (a : ℕ) := (read e.xs a, read e.ys a)

theorem prod_common {P : SitePlan} {o n : Row} (hp : Products P o n) {w i j : ℕ}
    (ho : One (P.layout o.t) w i j) (hn : One (P.layout n.t) w i j) :
    o.slope P (atom w i j) + n.slope P (atom w i j) ≠ 0 := by
  have he := hp w 1 (fun _ => i) (fun _ => j) 1 (by decide) (Equiv.Perm.isCycleOn_of_subsingleton _ _)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _) (fun _ => ho) (fun _ => hn)
  let A : FieldAt P w := o.slope P (atom w i j)
  let B : FieldAt P w := n.slope P (atom w i j)
  change (∏ _ : Fin 1, B) ≠ (-1 : FieldAt P w)^1 * ∏ _ : Fin 1, A at he
  simp only [Fin.prod_univ_one,pow_one,neg_one_mul] at he
  intro hz; change A+B=0 at hz; apply he; linear_combination hz

/-- Uses only the two local poses, not an extra p-sized guess or a synthetic wide curve. -/
theorem common_readings {G : Comparison} {U : ℕ} (hu : 0<U) {e : Link} (hc : G.Common e)
    (hw : wrappers G.P e.bits ≤ U) : (readings e '' G.candidates).ncard ≤ (2*U)^9 := by
  obtain ⟨ex,ey,bits⟩ := e
  let e : Link := ⟨ex,ey,bits⟩
  let A := G.old.slope G.P e
  let B := G.new.slope G.P e
  let poses (a : ℕ) : Pose G.P bits × Pose G.P bits := (pose G.P (Slot.mk ex bits) a (G.n-a),pose G.P (Slot.mk ey bits) a (G.n-a))
  let z (a : ℕ) : (Pose G.P bits × Pose G.P bits) × FieldAt G.P bits := (poses a,digit G.P (read (Slot.mk ex bits) a))
  let T := z '' G.candidates
  have hx {a : ℕ} (ha : a ∈ G.candidates) := G.old.equation G.P hc.oldUnit (ha.oldPass _ hc.oldMem)
  have hn {a : ℕ} (ha : a ∈ G.candidates) := G.new.equation G.P hc.newUnit (ha.newTests G _ hc.newMem)
  dsimp only [Link.xs,Link.ys] at hx hn
  have codes : T.ncard ≤ (2*U)^9 := by
    apply (E66LinkCount.ncard_le_image_mul_fiber T Prod.fst 2 (by
      intro c _
      let X : FieldAt G.P bits := E66PhysicalGraph.target G.P (Slot.mk ex bits) G.n c.1
      let Y : FieldAt G.P bits := (E66PhysicalGraph.target G.P (Slot.mk ey bits) G.n c.2 : FieldAt G.P bits) - G.old.off G.P e - G.new.off G.P e
      apply (Set.ncard_le_ncard_of_injOn Prod.snd (t := {x | x^2/A + (X-x)^2/B=Y}) ?_ ?_).trans
        (E66Cycle.ncard_common A B X Y hc.nonopp)
      · rintro _ ⟨⟨a,ha,rfl⟩,hz⟩
        change poses a=c at hz; subst c
        have xs := pose_digits G.P (Slot.mk ex bits) (Nat.add_sub_of_le ha.le)
        have ys := pose_digits G.P (Slot.mk ey bits) (Nat.add_sub_of_le ha.le)
        change digit G.P (read (Slot.mk ex bits) a)^2/A + (X-digit G.P (read (Slot.mk ex bits) a))^2/B=Y
        have H : X-digit G.P (read (Slot.mk ex bits) a) = digit G.P (read (Slot.mk ex bits) (G.n-a)) := by
          change E66PhysicalGraph.target _ _ _ _ - _ = _; rw [← xs,add_sub_cancel_left]
        rw [H]; dsimp only [Y]; rw [← ys,hx ha,hn ha]; dsimp [A,B]; ring
      · intro v hv r hr eq; exact Prod.ext (hv.2.trans hr.2.symm) eq)).trans
    have hh : (Prod.fst '' T).ncard ≤ (16 * wrappers G.P bits)^2 := by
      apply (Prod.fst '' T).ncard_le_card.trans_eq
      simp only [Nat.card_eq_fintype_card,Pose,Fintype.card_prod,Fintype.card_fin,wrappers]; ring
    have W : 16*wrappers G.P bits ≤ (2*U)^4 := calc
      _ ≤ 16*U := Nat.mul_le_mul_left _ hw
      _ ≤ 16*U^4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
      _ = _ := by ring
    calc _ ≤ ((2*U)^4)^2*(2*U) := Nat.mul_le_mul (hh.trans (Nat.pow_le_pow_left W 2)) (by omega)
         _ = _ := by ring
  -- The code recovers both raw digits, so project via one representative per observation.
  have pick (r : readings e '' G.candidates) : ∃ a ∈ G.candidates, readings e a=r.val := r.2
  let rep (r : readings e '' G.candidates) := (pick r).choose
  have hf (r : readings e '' G.candidates) := (pick r).choose_spec
  let f (r : readings e '' G.candidates) : T := ⟨z (rep r),rep r,(hf r).1,rfl⟩
  have inj : Function.Injective f := by
    intro r s eq
    have E := congrArg Subtype.val eq
    change z (rep r) = z (rep s) at E
    obtain ⟨cc,dd⟩ := Prod.mk.inj E
    apply Subtype.ext; rw [← (hf r).2,← (hf s).2]; apply Prod.ext
    · exact raw_ext G.P dd (congrArg (fun k : Pose G.P bits × Pose G.P bits => k.1.2.2.2.2) cc)
    · exact raw_ext G.P (by change digit G.P (read (Slot.mk ey bits) (rep r))=digit G.P (read (Slot.mk ey bits) (rep s)); rw [hx (a := rep r) (hf r).1,hx (a := rep s) (hf s).1,show digit G.P (read (Slot.mk ex bits) (rep r))= _ from dd])
        (congrArg (fun k : Pose G.P bits × Pose G.P bits => k.2.2.2.2.2) cc)
  exact (Nat.card_le_card_of_injective f inj).trans codes
end E66Incidence
