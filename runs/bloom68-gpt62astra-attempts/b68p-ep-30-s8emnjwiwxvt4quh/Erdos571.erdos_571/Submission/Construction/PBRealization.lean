import Submission.Construction.PBDemand
import Submission.Construction.PBPower
import Submission.Algebraic.BCLower

/-! # The balanced private-port realization of every sparse rational

`canonical_certificate` gives the *same* `PBase.Page` to both the upper
interval-budget argument and the balanced lower-bound argument. `Seed.lower`
applies to all sufficiently large fixed powers, not to an overlapping family.
The namespace `Seed` also provides the density/colour/graph interface used to
start densification once an ordinary upper estimate has been supplied. -/
namespace PP.PB
open Filter Asymptotics SimpleGraph
noncomputable section
open Classical

/-- Upper-side hypotheses and lower-side certificate for one particular page. -/
structure Seed (T : Page) (β : ℝ) : Prop where
  length : 2≤T.k
  span : T.lo<T.hi
  pos_beta : 0<β
  short : β*(T.k:ℝ)<1
  budget : T.Budget β
  links_pos : 0<T.p
  fraction : β=(T.p:ℝ)/T.e
  balanced : BC.Balanced (base T) T.e

theorem a_add_links {T : Page} (hk : 0<T.k) : T.a+T.p=T.e := by
  have mul := congrArg (· * T.p) (Nat.sub_add_cancel hk : T.k-1+1=T.k)
  rw [Nat.add_mul,Nat.one_mul] at mul; simp only [Page.a,Page.e,add_assoc,mul]

theorem schedule_seed {k : ℕ} (hk : 2≤k) (n d : ℕ) :
    Seed (schedule k n d) ((n+1+d : ℕ)/(↑(schedule k n d).e : ℝ)) := by
  let T := schedule k n d
  have eq := schedule_e k n d
  have hp : 0<n+1+d := by omega
  have he : 0<(T.e:ℝ) := by change 0<(↑(schedule k n d).e:ℝ); rw [eq]; positivity
  refine ⟨hk,Nat.succ_pos _,div_pos (Nat.cast_pos.mpr hp) he,?_,schedule_budget k n d,?_,?_,schedule_balanced hk n d⟩
  · rw [div_mul_eq_mul_div,div_lt_one he]; change (↑(n+1+d:ℕ):ℝ)*k < (schedule k n d).e
    rw [eq]; exact_mod_cast (by rw [Nat.mul_comm]; omega : (n+1+d)*k<n+1+k*(n+1+d))
  · rw [schedule_p]; exact hp
  · rw [schedule_p]

/-- Counts for the explicit `(q-1)/p` construction, with no coprimality
requirement. This includes `p=1` and unreduced reciprocal fractions. -/
theorem canonical_certificate {p q : ℕ} (hp : 0<p) (hlt : 2*p<q) :
    let T := canonical p q
    T.p=p ∧ T.e=q ∧ T.a+p=q ∧ Seed T ((p:ℝ)/q) := by
  let k := (q-1)/p
  let n := (q-1)%p
  let d := p-(n+1)
  let T := schedule k n d
  obtain ⟨hk,hp',hq'⟩ := params_spec hp hlt
  change p=n+1+d at hp'; change q=n+1+k*p at hq'
  have links : T.p=p := (schedule_p k n d).trans hp'.symm
  have edges : T.e=q := (schedule_e k n d).trans (by rw [←hp']; exact hq'.symm)
  have a := a_add_links (T:=T) (show 0<k by omega); rw [links,edges] at a
  have ratio : ((n+1+d : ℕ):ℝ)/T.e=(p:ℝ)/q := by rw [←hp',edges]
  exact ⟨links,edges,a,ratio ▸ schedule_seed hk n d⟩

namespace Seed
variable {T : Page} {β : ℝ} (S : Seed T β)
include S

theorem tree : (base T).IsTree := base_tree S.length S.span

theorem edge_count : (base T).edgeFinset.card=T.e := base_edge_card S.length S.span

theorem nonroot_count : T.interiors.card=T.a := interior_card S.span (by have := S.length; omega)

theorem root_count : T.roots.card=T.p+1 := PL.card_roots T S.span

theorem nonroots_pos : 0<T.interiors.card := by rw [S.nonroot_count,Page.a]; have := S.span; omega

theorem edges_pos : 0<(base T).edgeFinset.card := by rw [S.edge_count,Page.e]; have := S.span; omega

theorem balanced_edges : BC.Balanced (base T) (base T).edgeFinset.card := S.edge_count ▸ S.balanced

theorem both_colours : ∃ i j : Fin T.interiors.card, (base T).Adj (.inr i) (.inr j) :=
  nonroot_edge S.length S.links_pos

theorem deficit : T.interiors.card+T.p=(base T).edgeFinset.card := by
  rw [S.edge_count,S.nonroot_count]; exact a_add_links (by have := S.length; omega)

theorem exponent : 2-(T.interiors.card:ℝ)/(base T).edgeFinset.card=1+β := by
  rw [S.fraction,←S.edge_count]
  have h : (T.interiors.card:ℝ)+T.p=(base T).edgeFinset.card := by exact_mod_cast S.deficit
  have e : (↑(base T).edgeFinset.card:ℝ)≠0 := Nat.cast_ne_zero.mpr S.edges_pos.ne'
  field_simp; linarith only [h]

theorem density : ((base T).edgeFinset.card:ℝ)/T.interiors.card=1/(1-β) := by
  have h : (T.interiors.card:ℝ)/(base T).edgeFinset.card=1-β := by linarith only [S.exponent]
  rw [←h,one_div,inv_div]

theorem small_beta : β < 1/(T.k:ℝ) := (lt_div_iff₀ (Nat.cast_pos.mpr (by have := S.length; omega))).mpr S.short

/-- BC's ordinary extremal-number lower bound with exponent `1+β`. -/
theorem lower : ∃ t₀ : ℕ, ∀ t > t₀,
    (fun n : ℕ => (n:ℝ)^(1+β)) =O[atTop] (fun n => (extremalNumber n (BC.power (base T) t) : ℝ)) := by
  rw [←S.exponent]
  exact BC.balanced_tree_lower S.nonroots_pos S.edges_pos.ne' _ S.tree rfl S.balanced_edges

/-- Assembly point for an independently proved ordinary upper: the same
balanced connected bipartite base works for every sufficiently large `t`. -/
theorem theta (upper : ∀ t : ℕ, 0<t → (fun n : ℕ => (extremalNumber n (graph T t) : ℝ)) =O[atTop]
    (fun n => (n:ℝ)^(1+β))) : ∃ t₀ : ℕ, ∀ t > t₀,
    (fun n : ℕ => (extremalNumber n (BC.power (base T) t) : ℝ)) =Θ[atTop] (fun n => (n:ℝ)^(1+β)) := by
  obtain ⟨t₀,h⟩ := S.lower; exact ⟨t₀,fun t ht => ⟨upper t (by omega),h t ht⟩⟩

end Seed

/-- Rational-number API; `β` itself, rather than a separately supplied real
fraction, occurs in every density and extremal estimate. -/
theorem rational_seed (β : ℚ) (hb : 0<β) (hh : β<1/2) : ∃ T : Page, Seed T (β:ℝ) := by
  have hn := Rat.num_pos.mpr hb
  obtain ⟨p,hp⟩ := Int.eq_ofNat_of_zero_le hn.le
  have hrep := β.num_div_den; rw [hp,Int.cast_natCast] at hrep
  have hd : 0<(β.den:ℚ) := Nat.cast_pos.mpr β.den_pos
  have hh' := (div_lt_iff₀ hd).mp (hrep.trans_lt hh)
  have hlt : 2*p<β.den := by exact_mod_cast (show 2*(p:ℚ)<β.den by linarith only [hh'])
  have eq : (p:ℝ)/β.den=(β:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_natCast] using congrArg (fun x : ℚ => (x:ℝ)) hrep
  exact ⟨_,eq ▸ (canonical_certificate (by omega : 0<p) hlt).2.2.2⟩

/-- **Sparse private-port theorem.** The integer counts, interval budget,
rooted density, and ordinary single-graph lower bound hold simultaneously.
The page is chosen once, before the threshold and the powers/hosts. -/
theorem sparse_power_lower (p q : ℕ) (hp : 0<p) (hlt : 2*p<q) :
    ∃ T : Page, 2≤T.k ∧ T.lo<T.hi ∧ T.Budget ((p:ℝ)/q) ∧ T.p=p ∧ T.e=q ∧ T.a+p=q ∧
      (base T).IsTree ∧ (base T).edgeFinset.card=q ∧ BC.Balanced (base T) q ∧
      ((base T).edgeFinset.card:ℝ)/T.interiors.card=1/(1-(p:ℝ)/q) ∧
      ∃ t₀ : ℕ, ∀ t > t₀, (graph T t).IsBipartite ∧
        (∀ {V : Type} (G : SimpleGraph V), Packed T t G ↔ graph T t ⊑ G) ∧
        ((fun n : ℕ => (n:ℝ)^(1+(p:ℝ)/q)) =O[atTop] (fun n => (extremalNumber n (graph T t) : ℝ))) := by
  obtain ⟨links,edges,nonroots,S⟩ := canonical_certificate hp hlt
  obtain ⟨t₀,lo⟩ := S.lower
  refine ⟨canonical p q,S.length,S.span,S.budget,links,edges,nonroots,S.tree,S.edge_count.trans edges,?_,S.density,
    t₀,fun t ht => ⟨power_bipartite S.length S.span t,fun _ => packed_iff S.span (by omega),lo t ht⟩⟩
  exact congrArg (BC.Balanced (base (canonical p q))) edges ▸ S.balanced

end
end PP.PB
