import Submission.FinitePictures25

/-! Dense exact four-slot secondary data with a fixed fourth direction is
impossible under finite primary sparsity. The primary slot alphabets can
OVERLAP as point sets: a finite recoloring of actual primary vertices repairs
this after the exact data have been chosen, without losing its density. -/

open scoped Classical EuclideanGeometry
open EuclideanGeometry Finset Function
namespace Erdos101.FinitePictures25
open Multicopy25

private theorem color_count {A : Type*} [Fintype A] (f : Fin 4 → A) (hf : Injective f) :
    Fintype.card (A → Fin 4) ≤ 256*((univ : Finset (A → Fin 4)).filter fun c => ∀i,c (f i)=i).card := by
  classical
  let Good := (univ : Finset (A → Fin 4)).filter fun c => ∀i,c (f i)=i
  let key (c : A → Fin 4) : (Fin 4 → Fin 4) × Good := (c ∘ f,⟨extend f id c,mem_filter.mpr ⟨mem_univ _,hf.extend_apply id c⟩⟩)
  have hk : Injective key := by
    intro c d h; funext a
    by_cases ha : ∃i,f i=a
    · obtain ⟨i,rfl⟩ := ha
      exact congrArg (fun k : (Fin 4 → Fin 4) × Good => k.1 i) h
    · have he : extend f id c a=extend f id d a := congrArg (fun k : (Fin 4 → Fin 4) × Good => k.2.val a) h
      simpa only [extend_apply' _ _ _ ha] using he
  have hk' := Fintype.card_le_of_injective key hk
  norm_num [Good,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hk' ⊢
  simpa only [Fintype.card_subtype] using hk'

theorem rich_rainbow {A E : Type*} [Fintype A] [Fintype E] (v : E → Fin 4 → A) (hv : ∀e,Injective (v e)) :
    ∃c:A → Fin 4, Fintype.card E ≤ 256*((univ : Finset E).filter fun e => ∀i,c (v e i)=i).card := by
  classical
  let G (c : A → Fin 4) (e : E) := ∀i,c (v e i)=i
  have eqc : (∑ e:E, ((univ : Finset (A→Fin 4)).filter fun c => G c e).card)=
       ∑ c:A→Fin 4, ((univ : Finset E).filter fun e => G c e).card := by
    simp only [card_filter]; exact sum_comm
  by_contra! hc
  have hc' := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (A → Fin 4)).Nonempty) (fun c _ => hc c)
  rw [sum_const,card_univ,←mul_sum,←eqc,mul_sum] at hc'
  have hge := Finset.sum_le_sum (s := (univ : Finset E)) (fun e _ => color_count (v e) (hv e))
  rw [sum_const,card_univ] at hge
  dsimp only [G] at hc'
  simp only [Nat.nsmul_eq_mul] at hge hc'
  rw [Nat.mul_comm (Fintype.card E)] at hge
  exact (not_lt_of_ge hge) hc'

universe u v

/-- Exact complex quartets on possibly overlapping true slot catalogues. This is
the affine endpoint of the four-slot peeling argument. The true no-five site
set is not inferred from, or otherwise tied to, the secondary configuration. -/
theorem Sparse.no_quartet (h : Sparse) (κ : ℝ) (hκ : 0 < κ) : ∃ M:ℕ,
    ∀ {E : Type v} [Fintype E] {P : Fin 4 → Type u} [∀i,Fintype (P i)]
      (v : (i:Fin 4) → E → P i) (q : (i:Fin 4) → P i → ℝ²) (S : Set ℝ²),
      M ≤ Fintype.card E → (∀ i,κ*(Fintype.card (P i):ℝ)^2 ≤ Fintype.card E) →
      (∀i j:Fin 4,i≠j → Injective fun e => (v i e,v j e)) → (∀i,Injective (q i)) →
      (∀e,Injective (fun i => q i (v i e))) → NonCollinearFor 5 S →
      (∀e i,q i (v i e)∈S) → (∀e,Collinear ℝ (Set.range fun i => q i (v i e))) →
      ∀(m b : (i:Fin 4) → P i → ℂ) (z : E → ℂ × ℂ) (τ : ℂ),
      (∀p,m 3 p=τ) → Injective (fun p => (m 3 p,b 3 p)) →
      (∀e i j,i≠j → m i (v i e)≠m j (v j e)) →
      (∀e i,(z e).2=m i (v i e)*(z e).1+b i (v i e)) → False := by
  classical
  obtain ⟨d,hd⟩ := exists_nat_gt (2304 / κ)
  have hdκ : (2304:ℝ) < d*κ := (div_lt_iff₀ hκ).mp hd
  have hd0 : 0<d := by by_contra! h'; obtain rfl := Nat.eq_zero_of_le_zero h'; norm_num at hdκ
  obtain ⟨N,hN⟩ := h.no_carrier hd0
  refine ⟨(N+1)^2,?_⟩
  intro E _ P _ v q S hN' hdense hpair hq hqd hcap hmem hlin m b z τ hτ hmb hdir hz
  let B := univ.sup (fun i => Fintype.card (P i))
  have hB (i) : Fintype.card (P i)≤B := le_sup (f:=fun i=>Fintype.card (P i)) (mem_univ i)
  obtain ⟨i₀,-,hi₀⟩ := exists_mem_eq_sup (univ : Finset (Fin 4)) univ_nonempty (fun i => Fintype.card (P i))
  have hBD : κ*(B:ℝ)^2 ≤ Fintype.card E := by simpa only [B,hi₀] using hdense i₀
  have hEN : Fintype.card E ≤ B*B := (Fintype.card_le_of_injective _ (hpair 0 1 (by decide))).trans <| by
    rw [Fintype.card_prod]; exact Nat.mul_le_mul (hB _) (hB _)
  have hNN : N≤3*B := by by_contra! hlt; nlinarith
  let A := Set.range (fun p : Σ i,P i => q p.1 p.2)
  let : Fintype A := Fintype.ofFinite _
  let a (i:Fin 4) (p:P i) : A := ⟨q i p,⟨⟨i,p⟩,rfl⟩⟩
  obtain ⟨c,hC⟩ := rich_rainbow (fun e i => a i (v i e)) (fun e i j hij => hqd e (congrArg Subtype.val hij))
  let N' := (univ : Finset E).filter fun e => ∀i,c (a i (v i e))=i
  have hc (e) (he:e∈N') (i) : c (a i (v i e))=i := (mem_filter.mp he).2 i
  let Z := univ.filter fun p:P (3:Fin 4) => c (a 3 p)=3
  let V := univ.filter fun p : Σ i:Fin 3,P i.castSucc => c (a p.1.castSucc p.2)=p.1.castSucc
  let t := v 3
  let f (e:E) (j:Fin 3) : Σ i:Fin 3,P i.castSucc := ⟨j,v j.castSucc e⟩
  let site (p : Σ i:Fin 3,P i.castSucc) : ℝ² := q p.1.castSucc p.2
  have hcv {i j:Fin 4} {s : P i} {w : P j} (he : q i s=q j w) : c (a i s)=c (a j w) := congrArg c (Subtype.ext he)
  have hV : Set.InjOn site (↑V) := by
    rintro ⟨i,s⟩ hs ⟨j,w⟩ hw hh
    have e1 := (mem_filter.mp hs).2
    have e2 := (mem_filter.mp hw).2
    have hij : i=j := Fin.castSucc_inj.mp <| e1.symm.trans ((hcv hh).trans e2)
    subst j
    exact congrArg (Sigma.mk i) (hq i.castSucc hh)
  have extract (e e':E) (i:Fin 3) (he : f e i=f e' i) : v i.castSucc e=v i.castSucc e' := by
    simpa only [f,Sigma.mk.inj_iff,heq_eq_eq,true_and] using he
  let H : RealHost Z V N' t f := {
    tag := q 3, site := site, actual := S, cap := hcap
    tag_on := (hq 3).injOn, site_on := hV
    tag_in := fun e he => mem_filter.mpr ⟨mem_univ _,hc e he _⟩
    site_in := fun e he j => mem_filter.mpr ⟨mem_univ _,hc e he _⟩
    tag_mem := fun e _ => hmem e 3, site_mem := fun e _ j => hmem e j.castSucc
    sep := by
      intro e he e' he' j hh
      have h3 : j.castSucc = (3:Fin 4) := (hc e' he' j.castSucc).symm.trans ((hcv hh).trans (hc e he 3))
      exact j.castSucc_ne_last h3
    inj := fun e _ i j hij => congrArg Sigma.fst hij
    line := by
      intro e _; apply (hlin e).subset
      rintro _ (rfl|⟨i,rfl⟩)
      · exact ⟨3,rfl⟩
      · exact ⟨i.castSucc,rfl⟩
    pair := fun j e _ e' _ he => hpair 3 j.castSucc j.castSucc_ne_last.symm
      (Prod.ext (congrArg (fun u : P 3 × (Σ i:Fin 3, P i.castSucc) => u.1) he) (extract _ _ _ (congrArg Prod.snd he)))
    pair' := fun i j hij e _ e' _ he => hpair i.castSucc j.castSucc (Fin.castSucc_inj.not.mpr hij)
      (Prod.ext (extract _ _ _ (congrArg Prod.fst he)) (extract _ _ _ (congrArg Prod.snd he))) }
  let C : Carrier N' t f := {
    tau := τ, coord := b 3, slope := fun p => m p.1.castSucc p.2, base := fun p => b p.1.castSucc p.2
    center := z
    fixed := fun e _ => by simpa only [hτ] using hz e 3
    red := fun e _ j => hz e j.castSucc
    transverse := fun e _ j hj => hdir e j.castSucc 3 j.castSucc_ne_last (hj.trans (hτ _).symm)
    distinct := fun e _ i j he => by
      by_contra! hij
      exact hdir e i.castSucc j.castSucc (Fin.castSucc_inj.not.mpr hij) (congrArg Prod.fst he) }
  have hv' : V.card≤3*B := (card_filter_le ..).trans <| by
    rw [card_univ,Fintype.card_sigma]
    exact (sum_le_card_nsmul _ _ B (fun i _ => hB i.castSucc)).trans_eq (by simp)
  have hz' : Z.card≤3*B := (card_filter_le ..).trans <| by rw [card_univ]; exact (hB 3).trans (by omega)
  have hr : (3*B)^2≤d*N'.card := by
    change Fintype.card E ≤ 256*N'.card at hC
    have hc' : (Fintype.card E:ℝ) ≤ 256*(N'.card:ℝ) := by exact_mod_cast hC
    have hpos : (0:ℝ) ≤ (B:ℝ)^2 := sq_nonneg _
    have hg := mul_le_mul_of_nonneg_right hdκ.le hpos
    have hh := mul_le_mul_of_nonneg_left (hBD.trans hc') (a:=(d:ℝ)) (by positivity)
    have leR : (3*(B:ℝ))^2 ≤ d*(N'.card:ℝ) := by nlinarith only [hg,hh]
    exact_mod_cast leR
  apply hN Z V N' t f hNN hz' hv' hr H C
  intro p hp p' hp' hb
  exact hmb (Prod.ext ((hτ _).trans (hτ _).symm) hb)

end Erdos101.FinitePictures25



