import Submission.WedgeCap

/-! External witnesses. The linear candidate bound is obtained using `tail_scale`, with
constants independent of the radius. Only *then* is a small positive radius chosen. -/
namespace E713.Wedge
open Gate Finset SimpleGraph Filter
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {G : SimpleGraph X}

def radius (E : ℕ) : ℝ := 1/E

/-- Ports at a fixed line flag that could have an already used external witness. -/
def avoid (G : SimpleGraph X) (τ : ℝ) (f : Edge X) (W : Finset X) :=
  W.biUnion fun w => if w ∈ near G τ f.2 then ∅ else nb G f.2 ∩ nb G w

private theorem avoid_card {m E : ℕ} (hE : 0 < E) (hn : Fintype.card X ≤ m^2) (f : Edge X) (W : Finset X) :
    (avoid G (radius E) f W).card ≤ W.card * (m/E) := by
  have hs : Real.sqrt (Fintype.card X) ≤ (m : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hn⟩
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => m/E) ?_).trans_eq (by simp)
  intro w _; split_ifs with h; · simp
  have hc : (co G f.2 w : ℝ) < radius E * Real.sqrt (Fintype.card X) := lt_of_not_ge
    fun e => h (mem_filter.mpr ⟨mem_univ _,Or.inr e⟩)
  apply (Nat.le_div_iff_mul_le hE).mpr
  change co G f.2 w * E ≤ m
  have h : (co G f.2 w : ℝ) * E ≤ m := by
    have hp : (0:ℝ) < E := by exact_mod_cast hE
    rw [radius,one_div,mul_comm (E:ℝ)⁻¹,← div_eq_mul_inv,lt_div_iff₀ hp] at hc
    exact hc.le.trans hs
  exact_mod_cast h

private theorem external_root {τ t} {f : Edge X} {z} {W : Finset X} (hz : z ∈ ports G (external G τ t) f)
    (good : z ∉ avoid G τ f W) : t ≤ (remain G f z W).card := by
  apply (mem_ports.mp hz).2.2.trans; apply card_le_card; intro w hw
  obtain ⟨hnb,hn⟩ := mem_sdiff.mp hw
  refine mem_sdiff.mpr ⟨hnb,fun hW => good (mem_biUnion.mpr ⟨w,hW,?_⟩)⟩
  rw [if_neg hn]; exact mem_inter.mpr ⟨mem_nb.mpr (mem_ports.mp hz).1, mem_nb.mpr (mem_nb.mp (mem_inter.mp hnb).2).symm⟩

private theorem external_test {τ t} {f : Edge X} {z} {W : Finset X} (hz : z ∈ ports G (external G τ t) f)
    (good : f.1 ∉ W.biUnion (nb G)) : t ≤ (remain G f z W).card := by
  apply (mem_ports.mp hz).2.2.trans; apply card_le_card; intro w hw
  obtain ⟨hnb,_⟩ := mem_sdiff.mp hw
  exact mem_sdiff.mpr ⟨hnb,fun hW => good (mem_biUnion.mpr ⟨w,hW,mem_nb.mpr (mem_nb.mp (mem_inter.mp hnb).1).symm⟩)⟩

private theorem external_copy {a m k E C} (A : Pool G (external G (radius E) (extra k)) a m)
    (H : Fan A.F (shared G (external G (radius E) (extra k))) 8) (hE : 0 < E) (hn : Fintype.card X ≤ m^2)
    (hd : ∀ x, (nb G x).card ≤ C*m) (enough : reserve k + reserve k*(C*m) +
      (reserve k + 8*(reserve k*(m/E)))*(C*m) < H.Q.card) : graph k ⊑ G := by
  apply embed A H.root H.inside; intro W hw
  let U := W.biUnion (nb G)
  have hU : U.card ≤ reserve k*(C*m) := by
    apply card_biUnion_le.trans
    exact ((sum_le_card_nsmul _ _ _ fun w _ => hd w).trans_eq (Nat.nsmul_eq_mul ..)).trans (Nat.mul_le_mul_right _ hw)
  let anc := A.F.filter (fun f => f.1 ∈ U)
  have ha : anc.card ≤ reserve k*(C*m) := (card_le_card_of_injOn Prod.fst (fun _ h => (mem_filter.mp h).2)
    (A.ainj.mono (filter_subset ..))).trans hU
  let V := W ∪ univ.biUnion (fun l => avoid G (radius E) (H.root l) W)
  have hV : V.card ≤ reserve k + 8*(reserve k*(m/E)) := by
    apply (card_union_le ..).trans (Nat.add_le_add hw (card_biUnion_le.trans ?_))
    calc _ ≤ ∑ _ : Fin 8, reserve k*(m/E) := sum_le_sum fun l _ => (avoid_card hE hn _ _).trans (Nat.mul_le_mul_right _ hw)
         _ = _ := by simp
  let S := ports G (external G (radius E) (extra k))
  have hhit : (hits A.F S V).card ≤ (reserve k+8*(reserve k*(m/E)))*(C*m) :=
    (card_hits fun x _ => (A.multiplicity x).trans (hd x)).trans (Nat.mul_le_mul_right _ hV)
  let bad := hits A.F ends W ∪ anc ∪ hits A.F S V
  have hbad : bad.card < H.Q.card := by
    apply (card_union_le ..).trans_lt
    apply (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add ((A.endsHit W).trans hw) ha)) hhit).trans_lt enough
  obtain ⟨f,hf,fr⟩ := outside hbad
  have notE : f ∉ hits A.F ends W := fun e => fr (mem_union_left _ (mem_union_left _ e))
  have notA : f.1 ∉ U := fun e => fr (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨H.sub hf,e⟩)))
  let c : H.Q := ⟨f,hf⟩
  have nz (i) : H.port c i ∉ V := fun hv => fr (mem_union_right _ (mem_hits.mpr ⟨H.sub hf,_,hv,(shared_spec (H.valid c i)).2.1⟩))
  apply offerOfShared A (H.sub hf) (fun x hx hW => notE (mem_hits.mpr ⟨H.sub hf,x,hW,hx⟩)) (H.port c) (H.valid c)
    (fun i hi => nz i (mem_union_left _ hi))
  · intro i; exact external_test (shared_spec (H.valid c i)).2.1 notA
  · intro i; apply external_root (shared_spec (H.valid c i)).2.2
    exact fun h => nz i (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩))

/-- Integer-scale off-scale estimate. The denominator `E` is chosen once for all hosts. -/
theorem external_scale (k d C : ℕ) (hC : 0 < C) : ∃ E : ℕ, 0 < E ∧ ∀ᶠ m : ℕ in atTop,
    ∀ {X : Type} [Fintype X] (G : SimpleGraph X), Fintype.card X ≤ m^2 → (graph k).Free G →
      (∀ x, (nb G x).card ≤ C*m) → d*badWedges G (radius E) (extra k) < m^4 := by
  let a := packConst d C; let b := 2*a^4; let D := 2*b*cap k
  let L := starFactor 1 D 8; let B := reserve k; let E := 2*L*8*B*C+1
  have hE : 0 < E := Nat.succ_pos _
  refine ⟨E,hE,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (b*C),tail_scale k (2*b) C hC,
    square_large (4*D*8) (4*D*8*C),square_large (2*L*B) (4*L*B*C)] with m hm hmass ht hb hsmall X _ G hn free hd
  by_contra! big; rw [← weight_external] at big
  obtain ⟨A⟩ := sample (by omega) hC hn hd big
  have h₁ := A.mass (by omega) hn hd hmass
  have h₂ := A.mass_le_tail (cap k)
  have h₃ := ht G hn free hd
  change m^4 ≤ b*_ at h₁
  have mass : (m^2)^2 ≤ D * pairCount A.F (shared G (external G (radius E) (extra k))) := by
    dsimp [D]; nlinarith only [h₁,Nat.mul_le_mul_left (2*b) h₂,h₃]
  obtain ⟨H,hQ⟩ := A.lightFan (by omega) hn hd mass (p := 8) (by nlinarith only [hb])
  apply free (external_copy A H hE hn hd ?_)
  change B+B*(C*m)+(B+8*(B*(m/E)))*(C*m) < H.Q.card
  change m^2 ≤ L*H.Q.card at hQ
  have hcut : (2*L*8*B*C)*(m/E)*m ≤ m^2 := calc
    _ ≤ E*(m/E)*m := by gcongr; exact Nat.le_succ _
    _ ≤ m*m := Nat.mul_le_mul_right _ (Nat.mul_div_le m E)
    _ = _ := by ring
  by_contra! hc
  nlinarith only [hQ,Nat.mul_le_mul_left (2*L) hc,hcut,hsmall]

end
end E713.Wedge
