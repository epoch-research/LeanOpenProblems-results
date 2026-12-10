import Submission.LineEnergy

/-! # Two hits on one fixed line, with an arbitrary third hit -/
noncomputable section
open Finset Filter Asymptotics EuclideanGeometry
open scoped EuclideanGeometry
namespace Erdos104.LineQuartic

abbrev Pose := ℝ² ≃ᵢ ℝ²

def coords (g : Pose) (p : ℝ²) : Pt := ((g p).ofLp 0,(g p).ofLp 1)

private lemma coords_inj (g : Pose) : Function.Injective (coords g) := by
  intro p q h; apply g.injective; apply PiLp.ext; intro i; fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private def makePoint (g : Pose) (p : Pt) := g.symm (WithLp.toLp 2 ![p.1,p.2])

private lemma coords_makePoint (g : Pose) (p : Pt) : coords g (makePoint g p) = p := by
  simp [coords,makePoint]

private def unit (p c : Pt) : Prop := (p.1-c.1)^2+(p.2-c.2)^2=1

private lemma unit_of_dist (g : Pose) {p c : ℝ²} (h : dist p c=1) : unit (coords g p) (coords g c) := by
  have hz := EuclideanSpace.dist_sq_eq (g p) (g c)
  rw [g.dist_eq,h,one_pow] at hz
  simpa [coords,unit,Real.dist_eq,Fin.sum_univ_two,sq_abs] using hz.symm

private lemma mid {x z : ℝ} {c : Pt} (hx : unit (x,0) c) (hz : unit (z,0) c) (hn : x ≠ z) :
    2*c.1=x+z := by
  dsimp [unit] at hx hz
  have h : (x-z)*(x+z-2*c.1)=0 := by linear_combination hx-hz
  have := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn); linarith

private lemma center_of_hits {x z : ℝ} {c p : Pt} (hx : unit (x,0) c) (hz : unit (z,0) c)
    (hp : unit p c) (hn : x≠z) (hv : p.2 ≠ 0) : hit (p.1,|p.2|) z x ∧
    ((x+z)/2,((p.1-x)*(p.1-z)+p.2^2)/(2*p.2))=c := by
  have hm := mid hx hz hn
  dsimp [unit] at hx hp
  have hY : 2*p.2*c.2 = (p.1-x)*(p.1-z)+p.2^2 := by linear_combination hx-hp+(x-p.1)*hm
  constructor
  · simp only [hit,sq_abs]; calc
      _ = ((p.1-x)*(p.1-z)+p.2^2)^2 + p.2^2*(x-z)^2 := by ring
      _ = _ := by rw [← hY]; linear_combination 4*p.2^2*hx+p.2^2*(3*x-z-2*c.1)*hm
  · apply Prod.ext (by dsimp; linarith) (by dsimp; field_simp; linear_combination -hY)

private def hits (P : Finset ℝ²) (s : Sphere ℝ²) : Finset ℝ² := by classical exact P.filter (·∈s)

/-- The line is the inverse image of the horizontal axis under `g`. We allow the
line to vary *along with the configuration*. -/
def doubleLineCircles (g : Pose) (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  {s | s.radius=1 ∧ 3≤(hits P s).card ∧ 2≤((hits P s).filter fun p => (coords g p).2=0).card}

def abscissae (g : Pose) (P : Finset ℝ²) : Finset ℝ :=
  (P.filter fun p => (coords g p).2=0).image fun p => (coords g p).1

def foldsite (p : Pt) : Pt := (p.1,|p.2|)

def folded (g : Pose) (P : Finset ℝ²) : Finset Pt :=
  (P.filter fun p => (coords g p).2≠0).image fun p => foldsite (coords g p)

private abbrev Datum := Σ (_ : ℝ), Σ (_ : Pt), ℝ×Bool

private def decode (g : Pose) (d : Datum) : Sphere ℝ² :=
  let z := d.1
  let p := d.2.1
  let x := d.2.2.1
  let v := if d.2.2.2 then p.2 else -p.2
  ⟨makePoint g ((x+z)/2, ((p.1-x)*(p.1-z)+v^2)/(2*v)),1⟩

lemma line_bound_finite (g : Pose) (P : Finset ℝ²) : (doubleLineCircles g P).Finite ∧
    (doubleLineCircles g P).ncard ≤ 2 * chords (abscissae g P) (folded g P) := by
  classical
  let A := abscissae g P; let V := folded g P
  let T : Finset Datum := A.sigma fun z => V.sigma fun p => (row A p z) ×ˢ (univ : Finset Bool)
  have hT : T.card=2*chords A V := by
    simp [T,chords,card_sigma,card_product,mul_sum,mul_comm]
  have hsub : doubleLineCircles g P ⊆ ((T.image (decode g) : Finset (Sphere ℝ²)) : Set _) := by
    intro s hs
    obtain ⟨hs,h3,h2⟩ := hs
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h2
    obtain ⟨ha,ha0⟩ := mem_filter.mp ha; obtain ⟨hb,hb0⟩ := mem_filter.mp hb
    have small : ({a,b}:Finset ℝ²).card < (hits P s).card := by simp [hab]; omega
    obtain ⟨p,hp,hne⟩ := exists_mem_notMem_of_card_lt_card small
    simp only [mem_insert,mem_singleton,not_or] at hne
    obtain ⟨ha,has⟩ := mem_filter.mp ha; obtain ⟨hb,hbs⟩ := mem_filter.mp hb; obtain ⟨hp,hps⟩ := mem_filter.mp hp
    let x := (coords g a).1; let z := (coords g b).1; let r := coords g p; let c := coords g s.center
    have hxa : (x,0)=coords g a := Prod.ext rfl ha0.symm
    have hzb : (z,0)=coords g b := Prod.ext rfl hb0.symm
    have hunit (w : ℝ²) (hw : w∈s) : unit (coords g w) c := unit_of_dist g ((mem_sphere.mp hw).trans hs)
    have hx : unit (x,0) c := hxa.symm ▸ hunit a has
    have hz : unit (z,0) c := hzb.symm ▸ hunit b hbs
    have hxr : x≠z := fun e => hab (coords_inj g (hxa.symm.trans ((congrArg (fun t : ℝ => (t,0)) e).trans hzb)))
    have hv : r.2≠0 := by
      intro e; have he : (r.1,0)=r := Prod.ext rfl e.symm
      have hux : unit (r.1,0) c := he.symm ▸ hunit p hps
      have hn : x≠r.1 := fun F => hne.1 (coords_inj g (he.symm.trans ((congrArg (fun t : ℝ => (t,0)) F.symm).trans hxa)))
      have hmid := mid hx hz hxr; have hmid' := mid hx hux hn
      apply hne.2; apply coords_inj g; change r = _
      rw [← he,← hzb]; exact Prod.ext (by dsimp; linarith) rfl
    obtain ⟨hmatch,hc⟩ := center_of_hits hx hz (hunit p hps) hxr hv
    let d : Datum := ⟨z,foldsite r,x,decide (0≤r.2)⟩
    have hxA : x∈A := mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,ha0⟩,rfl⟩
    have hzA : z∈A := mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hb0⟩,rfl⟩
    have hpV : foldsite r∈V := mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hv⟩,rfl⟩
    apply mem_image.mpr; refine ⟨d,?_,?_⟩
    · exact mem_sigma.mpr ⟨hzA,mem_sigma.mpr ⟨hpV,mem_product.mpr ⟨mem_filter.mpr ⟨hxA,hmatch⟩,mem_univ _⟩⟩⟩
    · apply Sphere.ext (coords_inj g ?_) hs.symm
      have hsg : (if decide (0≤r.2) then |r.2| else -|r.2|) = r.2 := by
        by_cases h : 0≤r.2 <;> simp [h,abs_of_nonneg,abs_of_neg,lt_of_not_ge]
      change coords g (makePoint g ((x+z)/2, ((r.1-x)*(r.1-z)+_^2)/(2*_))) = _
      rw [coords_makePoint]; simpa only [d,foldsite,hsg] using hc
  refine ⟨(finite_toSet _).subset hsub,?_⟩
  calc
    _ ≤ (((T.image (decode g)) : Finset _):Set _).ncard := Set.ncard_le_ncard hsub (finite_toSet _)
    _ = (T.image (decode g)).card := Set.ncard_coe_finset _
    _ ≤ T.card := card_image_le
    _ = _ := hT

theorem uniform_doubleLineCircles {ε : ℝ} (hε : 0<ε) : ∀ᶠ n : ℕ in atTop,
    ∀ (P : Finset ℝ²), P.card ≤ n → ∀ g : Pose, ((doubleLineCircles g P).ncard:ℝ) ≤ ε*(n:ℝ)^2 := by
  filter_upwards [uniform_chords (half_pos hε)] with n hn
  intro P hP g
  have ha : (abscissae g P).card ≤ n := card_image_le.trans ((card_filter_le ..).trans hP)
  have hv : (folded g P).card ≤ n := card_image_le.trans ((card_filter_le ..).trans hP)
  have hd : ∀p∈folded g P, 0<p.2 := by
    intro p hp; obtain ⟨a,ha,rfl⟩ := mem_image.mp hp; exact abs_pos.mpr (mem_filter.mp ha).2
  have h := hn (abscissae g P) (folded g P) ha hv hd
  have H : ((doubleLineCircles g P).ncard : ℝ) ≤ 2*chords (abscissae g P) (folded g P) := by exact_mod_cast (line_bound_finite g P).2
  linarith

/-- Double hits on any one line form a uniformly negligible contribution to Erdős 104. -/
theorem doubleLineCircles_isLittleO (P : ℕ → Finset ℝ²) (h : ∀n,(P n).card ≤ n) (g : ℕ → Pose) :
    (fun n : ℕ => ((doubleLineCircles (g n) (P n)).ncard : ℝ)) =o[atTop] (fun n:ℕ => (n:ℝ)^2) := by
  apply IsLittleO.of_bound; intro ε hε
  filter_upwards [uniform_doubleLineCircles hε] with n hn
  simpa only [norm_pow,Real.norm_natCast] using hn (P n) (h n) (g n)

end Erdos104.LineQuartic
