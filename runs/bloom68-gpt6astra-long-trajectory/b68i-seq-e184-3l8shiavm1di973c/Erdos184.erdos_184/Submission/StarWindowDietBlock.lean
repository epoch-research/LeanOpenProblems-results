import Submission.StarWindowDietGeometry

/-! # Simultaneous column, row, and full-mask tests for a fixed active color

All three probabilities below concern the SAME complete greedy-color history.
The scalar tests use an ordinary union over helpers; neither a history union
nor independence of any coloring indicators is asserted.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowDiet
open FiniteLaw StarWindowFiniteKernel StarWindowMask StarWindow
open StarWindowAtom StarWindowReturn StarWindowColor
variable {V W H C : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable [DecidableEq H] [Fintype C] [DecidableEq C]
variable {G:SimpleGraph V} {S:Finset V} {home:V→Option H} {P:Partition G S} {n:ℕ}

lemma color_filter_eq (J:Finset (Fin n)) (color:Fin n→C) (c:C)
    (hJ:∀j,color j=c→j∈J) :
    Finset.univ.filter (fun j=>color j=c) = J.filter (fun j=>color j=c) := by
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h=>⟨hJ j h,h⟩,fun h=>h.2⟩

/-- The one-law block bound, using full four-label masks and deterministic
active-slot variances. All its local inputs are instantiated from the physical
returned family in `StarWindowDietColors`. -/
theorem block_control_failure (F:Frozen P home (Fin n)) (e:W↪V)
    (R:SimpleGraph W) [DecidableRel R.Adj]
    (K:(j:ℕ)→History C j→Distribution C) (J:Finset (Fin n)) (c:C)
    {d gamma pi occ b Wcol tau s:ℝ}
    (hd:0<d) (hg:0<gamma) (hdegree:∀v,d≤(R.degree v:ℝ)) (hgap:HasGap R gamma)
    (hpi:0≤pi) (hocc0:0≤occ) (hb:0<b) (htau:0<tau)
    (hprob:∀j∈J,∀a:History C j.val,(K j.val a).weight c≤pi)
    (hocc:∀v,((J.filter fun j=>v∈atomMask F e j).card:ℝ)≤occ)
    (hcolumnJump:∀j∈J,∀u,(∑v∈atomTerminals F e j,if R.Adj v u then 1/(R.degree v:ℝ) else 0)≤b)
    (hcolumnTotal:∀u,(∑j∈J,∑v∈atomTerminals F e j,if R.Adj v u then 1/(R.degree v:ℝ) else 0)≤Wcol)
    (hcolumnThreshold:2*(pi*Wcol)+b*s≤1/256)
    (hrowThreshold:∀u,2*(pi*(occ*(R.degree u:ℝ)))+4*s≤(1/64:ℝ)*(R.degree u:ℝ))
    (hspectralThreshold:2*(pi*occ)+tau≤1/64)
    (hwhole:∀color,0<(historyLaw K n).weight color→Proper F.paths color)
    (hblock:∀color,0<(historyLaw K n).weight color→∀j,color j=c→j∈J) :
    (historyLaw K n).prob (fun color=>¬Control R (terminals F e Finset.univ color c) (shadows F e Finset.univ color c)) ≤
      (Fintype.card W:ℝ)*Psi (pi*J.card) (4*(2/gamma+4/d)) tau +
        2*(Fintype.card W:ℝ)*Real.exp (-s) := by
  let mu:=historyLaw K n
  let Tset:=fun color=>terminals F e Finset.univ color c
  let Dset:=fun color=>shadows F e Finset.univ color c
  have heT(color:History C n)(hc:0 < mu.weight color) :
      Tset color=(J.filter fun j=>color j=c).biUnion (atomTerminals F e) := by
    exact congrArg (fun I=>I.biUnion (atomTerminals F e)) (color_filter_eq J color c (hblock color hc))
  have heZ(color:History C n)(hc:0 < mu.weight color) :
      Tset color ∪ Dset color=(J.filter fun j=>color j=c).biUnion (atomMask F e) := by
    change fullMask F e Finset.univ color c = _
    rw [fullMask_eq_union,color_filter_eq J color c (hblock color hc)]
  have hcol(u:W) : mu.prob (fun color=>1/256<endpointColumn R (Tset color) u)≤Real.exp (-s) := by
    have ht:=set_weight_color_tail_on K J (atomTerminals F e)
      (fun v=>if R.Adj v u then 1/(R.degree v:ℝ) else 0)
      (fun _=>by split_ifs <;> positivity) c hpi hb
      (fun j hj=>hcolumnJump j hj u) hprob (hcolumnTotal u) s
    apply (prob_mono_support mu (fun color hc hbad=>?_)).trans ht
    unfold endpointColumn at hbad
    rw [heT color hc] at hbad
    exact lt_of_le_of_lt hcolumnThreshold hbad
  have hrow(u:W) : mu.prob (fun color=>(1/64:ℝ)*(R.degree u:ℝ)< maskDegree R (Tset color∪Dset color) u)≤Real.exp (-s) := by
    have ht:=set_weight_color_tail K J (atomMask F e)
      (fun v=>if R.Adj u v then (1:ℝ) else 0) (fun _=>by split_ifs <;> norm_num) c hpi
      (by norm_num:0<(4:ℝ)) (fun j=>row_atom_bound F e R j u) hprob (row_total F e R J hocc u) s
    apply (prob_mono_support mu (fun color hc hbad=>?_)).trans ht
    unfold maskDegree at hbad
    rw [heZ color hc] at hbad
    exact lt_of_le_of_lt (hrowThreshold u) hbad
  have hmat : mu.prob (fun color=>¬∀f:W→ℝ,smoothedMask R (Tset color∪Dset color) f≤(1/64:ℝ)*energy R f)≤
      (Fintype.card W:ℝ)*Psi (pi*J.card) (4*(2/gamma+4/d)) tau := by
    have ht:=finite_graph_mask_tail R hd hg hdegree hgap hpi hocc0 htau K J (atomMask F e) c
      (mask_card F e) hocc hprob
    apply (prob_mono_support mu (fun color hc hbad=>?_)).trans ht
    intro hsmall
    apply hbad
    intro f
    rw [heZ color hc]
    exact (hsmall f).trans (mul_le_mul_of_nonneg_right hspectralThreshold (energy_nonneg R f))
  have hcols : mu.prob (fun color=>¬∀u,endpointColumn R (Tset color) u≤1/256)≤
      (Fintype.card W:ℝ)*Real.exp (-s) := by
    have ht:=StarWindowSample.all_tests_failure mu
      (fun u color=>endpointColumn R (Tset color) u≤1/256) (fun _=>Real.exp (-s))
      (by intro u; simpa only [not_le] using hcol u)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using ht
  have hrows : mu.prob (fun color=>¬∀u,maskDegree R (Tset color∪Dset color) u≤(1/64:ℝ)*(R.degree u:ℝ))≤
      (Fintype.card W:ℝ)*Real.exp (-s) := by
    have ht:=StarWindowSample.all_tests_failure mu
      (fun u color=>maskDegree R (Tset color∪Dset color) u≤(1/64:ℝ)*(R.degree u:ℝ)) (fun _=>Real.exp (-s))
      (by intro u; simpa only [not_le] using hrow u)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using ht
  have hi : mu.prob (fun color=>¬Control R (Tset color) (Dset color))≤
      mu.prob (fun color=>(¬∀u,endpointColumn R (Tset color) u≤1/256) ∨
        ((¬∀u,maskDegree R (Tset color∪Dset color) u≤(1/64:ℝ)*(R.degree u:ℝ)) ∨
          ¬∀f:W→ℝ,smoothedMask R (Tset color∪Dset color) f≤(1/64:ℝ)*energy R f)) := by
    apply prob_mono_support
    intro color hc hb
    by_contra hn
    simp only [not_or,not_not] at hn
    exact hb ⟨proper_disjoint F e Finset.univ color (hwhole color hc) c,hn.1,hn.2.1,hn.2.2⟩
  apply hi.trans
  have hu1:=prob_or_le mu
    (fun color=>¬∀u,endpointColumn R (Tset color) u≤1/256)
    (fun color=>(¬∀u,maskDegree R (Tset color∪Dset color) u≤(1/64:ℝ)*(R.degree u:ℝ)) ∨
      ¬∀f:W→ℝ,smoothedMask R (Tset color∪Dset color) f≤(1/64:ℝ)*energy R f)
  have hu2:=prob_or_le mu
    (fun color=>¬∀u,maskDegree R (Tset color∪Dset color) u≤(1/64:ℝ)*(R.degree u:ℝ))
    (fun color=>¬∀f:W→ℝ,smoothedMask R (Tset color∪Dset color) f≤(1/64:ℝ)*energy R f)
  linarith
end StarWindowDiet
