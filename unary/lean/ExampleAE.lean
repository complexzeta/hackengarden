import UnaryCertificates

namespace UnaryGarden.Examples.AE
open Cert

/- The card names in the certificates index the two concrete hands below. -/
private abbrev a0 : C := (0,3328)
private abbrev a1 : C := (1,5248)
private abbrev a2 : C := (2,7480)
private abbrev a3 : C := (3,1280)
private abbrev a4 : C := (3,1284)
private abbrev a5 : C := (4,8960)
private abbrev a6 : C := (5,10880)
private abbrev a7 : C := (6,13101)
private abbrev a8 : C := (7,784)
private abbrev a9 : C := (8,148)
private abbrev a10 : C := (9,172)
private abbrev b0 : C := (0,5248)
private abbrev b1 : C := (1,7424)
private abbrev b2 : C := (2,8980)
private abbrev b3 : C := (3,1320)
private abbrev b4 : C := (3,1296)
private abbrev b5 : C := (4,10880)
private abbrev b6 : C := (5,13056)
private abbrev b7 : C := (6,16382)
private abbrev b8 : C := (7,808)
private abbrev b9 : C := (8,149)
private abbrev b10 : C := (9,173)

def leftHand : List C := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
def rightHand : List C := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]

private theorem state0 : W [] [] 1 :=
  .done (by decide)

private theorem state1 : W [a7] [b7] 3282 :=
  attack (a:=a7) (ar:=[]) (by decide) (.cons state0 .nil)

private theorem state2 : W [a7, a8] [b7, b8] 3306 :=
  attack (a:=a8) (ar:=[a7]) (by decide) (.cons state1 .nil)

private theorem state3 : W [a6, a7, a8] [b6, b7, b8] 5482 :=
  attack (a:=a6) (ar:=[a7, a8]) (by decide) (.cons state2 .nil)

private theorem state4 : W [a6, a7, a8, a9] [b6, b7, b8, b9] 5482 :=
  attack (a:=a9) (ar:=[a6, a7, a8]) (by decide) (.cons state3 .nil)

private theorem state5 : W [a5, a6, a7, a8, a9] [b5, b6, b7, b8, b9] 7402 :=
  attack (a:=a5) (ar:=[a6, a7, a8, a9]) (by decide) (.cons state4 .nil)

private theorem state6 : W [a2, a5, a6, a7, a8, a9] [b2, b5, b6, b7, b8, b9] 8902 :=
  attack (a:=a2) (ar:=[a5, a6, a7, a8, a9]) (by decide) (.cons state5 .nil)

private theorem state7 : W [a2, a4, a5, a6, a7, a8, a9] [b2, b4, b5, b6, b7, b8, b9] 8914 :=
  attack (a:=a4) (ar:=[a2, a5, a6, a7, a8, a9]) (by decide) (.cons state6 .nil)

private theorem state8 : W [a1, a2, a4, a5, a6, a7, a8, a9] [b1, b2, b4, b5, b6, b7, b8, b9] 11090 :=
  attack (a:=a1) (ar:=[a2, a4, a5, a6, a7, a8, a9]) (by decide) (.cons state7 .nil)

private theorem state9 : W [a1, a2, a4, a5, a6, a7, a8, a9, a10] [b1, b2, b4, b5, b6, b7, b8, b9, b10] 11090 :=
  attack (a:=a10) (ar:=[a1, a2, a4, a5, a6, a7, a8, a9]) (by decide) (.cons state8 .nil)

private theorem state10 : W [a0, a1, a2, a4, a5, a6, a7, a8, a9, a10] [b0, b1, b2, b4, b5, b6, b7, b8, b9, b10] 13010 :=
  attack (a:=a0) (ar:=[a1, a2, a4, a5, a6, a7, a8, a9, a10]) (by decide) (.cons state9 .nil)

private theorem state11 : W [a6, a7] [b6, b7] 5458 :=
  attack (a:=a6) (ar:=[a7]) (by decide) (.cons state1 .nil)

private theorem state12 : W [a6, a7, a10] [b6, b7, b10] 5458 :=
  attack (a:=a10) (ar:=[a6, a7]) (by decide) (.cons state11 .nil)

private theorem state13 : W [a5, a6, a7, a10] [b5, b6, b7, b10] 7378 :=
  attack (a:=a5) (ar:=[a6, a7, a10]) (by decide) (.cons state12 .nil)

private theorem state14 : W [a5, a6, a7, a8, a10] [b5, b6, b7, b8, b10] 7402 :=
  attack (a:=a8) (ar:=[a5, a6, a7, a10]) (by decide) (.cons state13 .nil)

private theorem state15 : W [a2, a5, a6, a7, a8, a10] [b2, b5, b6, b7, b8, b10] 8902 :=
  attack (a:=a2) (ar:=[a5, a6, a7, a8, a10]) (by decide) (.cons state14 .nil)

private theorem state16 : W [a2, a4, a5, a6, a7, a8, a10] [b2, b3, b5, b6, b7, b8, b10] 8938 :=
  attack (a:=a4) (ar:=[a2, a5, a6, a7, a8, a10]) (by decide) (.cons state15 .nil)

private theorem state17 : W [a1, a2, a4, a5, a6, a7, a8, a10] [b1, b2, b3, b5, b6, b7, b8, b10] 11114 :=
  attack (a:=a1) (ar:=[a2, a4, a5, a6, a7, a8, a10]) (by decide) (.cons state16 .nil)

private theorem state18 : W [a1, a2, a4, a5, a6, a7, a8, a9, a10] [b1, b2, b3, b5, b6, b7, b8, b9, b10] 11114 :=
  attack (a:=a9) (ar:=[a1, a2, a4, a5, a6, a7, a8, a10]) (by decide) (.cons state17 .nil)

private theorem state19 : W [a0, a1, a2, a4, a5, a6, a7, a8, a9, a10] [b0, b1, b2, b3, b5, b6, b7, b8, b9, b10] 13034 :=
  attack (a:=a0) (ar:=[a1, a2, a4, a5, a6, a7, a8, a9, a10]) (by decide) (.cons state18 .nil)

private theorem state20 : W [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10] 13050 :=
  attack (a:=a3) (ar:=[a0, a1, a2, a4, a5, a6, a7, a8, a9, a10]) (by decide) (.cons state10 (.cons state19 .nil))

/-- These are the physical cut bounds. A stem has one more green edge than its bound. -/
def position : NormalGarden.Position :=
  ⟨[26100, 17766912, 18753792, 19741296, 20711936, 20711944, 21710336, 22697216, 23684698, 24643104, 25624872, 26607960],
   [0, 17770753, 18758145, 19744297, 20712017, 20711969, 21714177, 22701569, 23691261, 24643153, 25624875, 26607963], []⟩

private theorem simulation : W leftHand rightHand 13050 ↔ NormalGarden.Win position :=
  draw_correct (w:=4) (d:=14) (h:=24) (z:=13050) (xs:=leftHand) (ys:=rightHand)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- With a universal variable first, either starter wins (class N). -/
theorem outcome : NormalGarden.Win position ∧ NormalGarden.Win (GardenQBF.flip position) :=
  ⟨simulation.1 state20,
   right_starts 26607963 (by decide) (by decide) (by decide)⟩

end UnaryGarden.Examples.AE
