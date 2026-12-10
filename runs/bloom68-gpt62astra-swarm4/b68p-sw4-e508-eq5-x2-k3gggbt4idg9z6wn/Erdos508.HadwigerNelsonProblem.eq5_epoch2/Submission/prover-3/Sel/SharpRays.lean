import Submission.Sel.SharpIn

/-! Reflecting the second diamond at the same inward tip and cycling through the three
even marks produces the four monochromatic rays needed by the terminal triangle. -/
namespace HNSel.Sharp
open Set Metric Filter ComplexConjugate
open scoped Topology
noncomputable section

def Flank (c : ℂ → Fin 3) (a : ℂ) (C : Fin 3) :=
    ∀ᶠ h in 𝓝 (0:ℂ), Out h → 0<h.re → c (a*(1+h))=C

def Ray (U : Set ℂ) (c : ℂ → Fin 3) (C : Fin 3) (a v : ℂ) :=
    ∀ᶠ t : ℝ in 𝓝[>] 0, a+(t:ℂ)*v ∈ U ∧ c (a+(t:ℂ)*v) = C

lemma reverse_tie {s : Pure} {b : Bool} (hs : Switch s 0 b) {c : ℂ → Fin 3} (hc : ProperThree s.mask c)
    {k : ℝ} (hk : |k|<1/10) (hg : nearAngle (-k) ∉ (mirror s).border) {C : Fin 3} (hC : Flank c (conj zeta) C) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, c (1+(t:ℂ)*inward k)=C := by
  have Hc : ProperThree (mirror s).mask (fun z => c (conj z)) := fun _ hx _ hy h => hc ((mirror_mem ..).mp hx) ((mirror_mem ..).mp hy) (by simpa only [← map_sub,Complex.norm_conj] using h)
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_conj.tendsto 0
  have flank : Flank (fun z => c (conj z)) zeta C := by
    filter_upwards [ht.eventually hC] with h H ho hr; simpa using H ((out_conj _).mpr ho) hr
  have H := forward (mirror_switch hs) Hc (by simpa using hk : |-k|<1/10) hg flank
  have hh : conj (inward (-k)) = inward k := by apply Complex.ext <;> simp [inward]
  filter_upwards [H] with t Ht; simpa [hh] using Ht.2

lemma radial_ray {s : Pure} {b : Bool} (hs : Switch s 0 b) {c : ℂ → Fin 3} {C : Fin 3}
    (h : Flank c 1 C) : Ray s.mask c C 1 1 := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  filter_upwards [(ht.eventually (local_hex hs)).filter_mono nhdsWithin_le_nhds,(ht.eventually h).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht₁ ht₂ hp
  have hh : Out (t:ℂ) := by simp [Out,Complex.normSq_apply]; nlinarith [show 0<t from hp,sq_nonneg t]
  simpa using And.intro (interior_subset (ht₁ (Or.inl hh))) (ht₂ hh hp)

lemma rotated_ray {s : Pure} {c : ℂ → Fin 3} {C : Fin 3} {v : ℂ}
    (hr : Ray s.mask (fun z => c (zeta*z)) C 1 v) : Ray s.mask c C zeta (zeta*v) := by
  filter_upwards [hr] with t ⟨hm,hc⟩; simpa only [mul_add,mul_one,mul_left_comm zeta (t:ℂ)] using And.intro (mask_rotate₂ hm) hc

/-- Both directions at both marked centers. The inward slope can be required to belong
to any neighborhood of zero; no measure assumption is needed on the border. -/
theorem four_rays {s : Pure} {b : Bool} (hs : Switch s 0 b) {c : ℂ → Fin 3} (hc : ProperThree s.mask c)
    (W : Set ℝ) (hW : W ∈ 𝓝 0) : ∃ k ∈ W, ∃ C : Fin 3, ∀ a ∈ ({1,zeta}:Set ℂ),
      Ray s.mask c C a a ∧ Ray s.mask c C a (a*inward k) := by
  obtain ⟨k,hkW,hk,hg₁,hg₂⟩ := choose_k s hW
  let d (z : ℂ) := c (zeta*z)
  let e (z : ℂ) := c (conj zeta*z)
  have hd : ProperThree s.mask d := rotProper hc
  have he : ProperThree s.mask e := by simpa only [d,e,← mul_assoc,ze_sq] using rotProper hd
  obtain ⟨A,hA'⟩ := outward_color hs hc
  obtain ⟨B,hB'⟩ := outward_color hs hd
  obtain ⟨C,hC'⟩ := outward_color hs he
  have hB : Flank c zeta B := hB'
  have hC : Flank c (conj zeta) C := hC'
  have hA : Flank d (conj zeta) A := by simpa only [Flank,d,← mul_assoc,ze_conj,one_mul] using hA'
  have hD : Flank d zeta C := by simpa only [Flank,d,← mul_assoc,ze_sq] using hC
  have hI := forward hs hc hk hg₁ hB
  have hJ := forward hs hd hk hg₁ hD
  have bc : B=C := by obtain ⟨t,⟨_,ht⟩,h⟩ := (hI.and (reverse_tie hs hc hk hg₂ hC)).exists; exact ht.symm.trans h
  have ca : C=A := by obtain ⟨t,⟨_,ht⟩,h⟩ := (hJ.and (reverse_tie hs hd hk hg₂ hA)).exists; exact ht.symm.trans h
  subst A; subst B
  refine ⟨k,hkW,C,?_⟩
  intro a ha; simp only [mem_insert_iff,mem_singleton_iff] at ha; rcases ha with rfl|rfl
  · exact ⟨radial_ray hs (by simpa only [Flank,one_mul] using hA'),by simpa only [one_mul,Ray] using hI⟩
  · exact ⟨by simpa using rotated_ray (radial_ray hs (by simpa only [Flank,one_mul] using hB' : Flank d 1 C)),rotated_ray hJ⟩

end
end HNSel.Sharp
