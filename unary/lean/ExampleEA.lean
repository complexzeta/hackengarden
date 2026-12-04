import UnaryCertificates

namespace UnaryGarden.Examples.EA
open Cert

/- The card names in the certificates index the two concrete hands below. -/
private abbrev a0 : C := (0,3328)
private abbrev a1 : C := (1,5248)
private abbrev a2 : C := (2,7468)
private abbrev a3 : C := (3,1296)
private abbrev a4 : C := (4,8960)
private abbrev a5 : C := (5,10880)
private abbrev a6 : C := (6,13113)
private abbrev a7 : C := (7,768)
private abbrev a8 : C := (7,772)
private abbrev a9 : C := (8,148)
private abbrev a10 : C := (9,172)
private abbrev b0 : C := (0,5248)
private abbrev b1 : C := (1,7424)
private abbrev b2 : C := (2,8964)
private abbrev b3 : C := (3,1320)
private abbrev b4 : C := (4,10880)
private abbrev b5 : C := (5,13056)
private abbrev b6 : C := (6,16382)
private abbrev b7 : C := (7,808)
private abbrev b8 : C := (7,784)
private abbrev b9 : C := (8,149)
private abbrev b10 : C := (9,173)

def leftHand : List C := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
def rightHand : List C := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]

private theorem state0 : ¬W [] [] 0 :=
  end_loss

private theorem state1 : ¬W [a10] [b10] 1 :=
  defense (by decide) (.cons ⟨(b10,[]), by decide, state0⟩ .nil)

private theorem state2 : ¬W [a6] [b6] 3154 :=
  defense (by decide) (.cons ⟨(b6,[]), by decide, state0⟩ .nil)

private theorem state3 : ¬W [a6, a10] [b6, b10] 3323 :=
  defense (by decide) (.cons ⟨(b6,[b10]), by decide, state1⟩ (.cons ⟨(b10,[b6]), by decide, state2⟩ .nil))

private theorem state4 : ¬W [a6, a7, a8, a10] [b6, b7, b8, b10] 3323 :=
  trim [6, 9] (by decide) state3

private theorem state5 : ¬W [a5] [b5] 1 :=
  defense (by decide) (.cons ⟨(b5,[]), by decide, state0⟩ .nil)

private theorem state6 : ¬W [a5, a7, a8, a10] [b5, b7, b8, b10] 1 :=
  trim [5] (by decide) state5

private theorem state7 : ¬W [a6] [b6] 3072 :=
  defense (by decide) (.cons ⟨(b6,[]), by decide, state0⟩ .nil)

private theorem state8 : ¬W [a5, a6] [b5, b6] 5335 :=
  defense (by decide) (.cons ⟨(b5,[b6]), by decide, state7⟩ (.cons ⟨(b6,[b5]), by decide, state5⟩ .nil))

private theorem state9 : ¬W [a5, a6, a8, a10] [b5, b6, b8, b10] 5335 :=
  trim [5, 6] (by decide) state8

private theorem state10 : ¬W [a5, a6, a7, a10] [b5, b6, b8, b10] 5335 :=
  trim [5, 6] (by decide) state8

private theorem state11 : ¬W [a8] [b8] 0 :=
  trim [] (by decide) state0

private theorem state12 : ¬W [a7] [b8] 0 :=
  trim [] (by decide) state0

private theorem state13 : ¬W [a7, a8] [b7, b8] 1 :=
  defense (by decide) (.cons ⟨(b7,[b8]), by decide, state11⟩ (.cons ⟨(b7,[b8]), by decide, state12⟩ .nil))

private theorem state14 : ¬W [a6] [b6] 3264 :=
  defense (by decide) (.cons ⟨(b6,[]), by decide, state0⟩ .nil)

private theorem state15 : ¬W [a6, a8] [b6, b8] 3264 :=
  trim [6] (by decide) state14

private theorem state16 : ¬W [a6, a7] [b6, b8] 3264 :=
  trim [6] (by decide) state14

private theorem state17 : ¬W [a6, a7, a8] [b6, b7, b8] 3282 :=
  defense (by decide) (.cons ⟨(b6,[b7, b8]), by decide, state13⟩ (.cons ⟨(b7,[b6, b8]), by decide, state15⟩ (.cons ⟨(b7,[b6, b8]), by decide, state16⟩ .nil)))

private theorem state18 : ¬W [a5, a7, a8] [b5, b7, b8] 1 :=
  trim [5] (by decide) state5

private theorem state19 : ¬W [a5, a6, a8] [b5, b6, b8] 5335 :=
  trim [5, 6] (by decide) state8

private theorem state20 : ¬W [a5, a6, a7] [b5, b6, b8] 5335 :=
  trim [5, 6] (by decide) state8

private theorem state21 : ¬W [a5, a6, a7, a8] [b5, b6, b7, b8] 5458 :=
  defense (by decide) (.cons ⟨(b5,[b6, b7, b8]), by decide, state17⟩ (.cons ⟨(b6,[b5, b7, b8]), by decide, state18⟩ (.cons ⟨(b7,[b5, b6, b8]), by decide, state19⟩ (.cons ⟨(b7,[b5, b6, b8]), by decide, state20⟩ .nil))))

private theorem state22 : ¬W [a5, a6, a7, a8, a10] [b5, b6, b7, b8, b10] 5499 :=
  defense (by decide) (.cons ⟨(b5,[b6, b7, b8, b10]), by decide, state4⟩ (.cons ⟨(b6,[b5, b7, b8, b10]), by decide, state6⟩ (.cons ⟨(b7,[b5, b6, b8, b10]), by decide, state9⟩ (.cons ⟨(b7,[b5, b6, b8, b10]), by decide, state10⟩ (.cons ⟨(b10,[b5, b6, b7, b8]), by decide, state21⟩ .nil)))))

private theorem state23 : ¬W [a6] [b6] 1407 :=
  defense (by decide) (.cons ⟨(b6,[]), by decide, state0⟩ .nil)

private theorem state24 : ¬W [a4] [b4] 1 :=
  defense (by decide) (.cons ⟨(b4,[]), by decide, state0⟩ .nil)

private theorem state25 : ¬W [a4, a6] [b4, b6] 3327 :=
  defense (by decide) (.cons ⟨(b4,[b6]), by decide, state23⟩ (.cons ⟨(b6,[b4]), by decide, state24⟩ .nil))

private theorem state26 : ¬W [a4, a6, a7, a8, a10] [b4, b6, b7, b8, b10] 3327 :=
  trim [4, 6] (by decide) state25

private theorem state27 : ¬W [a4, a5, a7, a8, a10] [b4, b5, b7, b8, b10] 1 :=
  trim [4] (by decide) state24

private theorem state28 : ¬W [a6, a10] [b6, b10] 3307 :=
  defense (by decide) (.cons ⟨(b6,[b10]), by decide, state1⟩ (.cons ⟨(b10,[b6]), by decide, state2⟩ .nil))

private theorem state29 : ¬W [a6, a8, a10] [b6, b7, b10] 3307 :=
  trim [6, 9] (by decide) state28

private theorem state30 : ¬W [a5, a8, a10] [b5, b7, b10] 1 :=
  trim [5] (by decide) state5

private theorem state31 : ¬W [a5, a6, a10] [b5, b6, b10] 5335 :=
  trim [5, 6] (by decide) state8

private theorem state32 : ¬W [a8] [b7] 1 :=
  defense (by decide) (.cons ⟨(b7,[]), by decide, state0⟩ .nil)

private theorem state33 : ¬W [a6, a8] [b6, b7] 3282 :=
  defense (by decide) (.cons ⟨(b6,[b7]), by decide, state32⟩ (.cons ⟨(b7,[b6]), by decide, state14⟩ .nil))

private theorem state34 : ¬W [a5, a8] [b5, b7] 1 :=
  trim [5] (by decide) state5

private theorem state35 : ¬W [a5, a6, a8] [b5, b6, b7] 5458 :=
  defense (by decide) (.cons ⟨(b5,[b6, b7]), by decide, state33⟩ (.cons ⟨(b6,[b5, b7]), by decide, state34⟩ (.cons ⟨(b7,[b5, b6]), by decide, state8⟩ .nil)))

private theorem state36 : ¬W [a5, a6, a8, a10] [b5, b6, b7, b10] 5483 :=
  defense (by decide) (.cons ⟨(b5,[b6, b7, b10]), by decide, state29⟩ (.cons ⟨(b6,[b5, b7, b10]), by decide, state30⟩ (.cons ⟨(b7,[b5, b6, b10]), by decide, state31⟩ (.cons ⟨(b10,[b5, b6, b7]), by decide, state35⟩ .nil))))

private theorem state37 : ¬W [a4, a6, a8, a10] [b4, b6, b7, b10] 3327 :=
  trim [4, 6] (by decide) state25

private theorem state38 : ¬W [a4, a5, a8, a10] [b4, b5, b7, b10] 1 :=
  trim [4] (by decide) state24

private theorem state39 : ¬W [a6, a10] [b6, b10] 3271 :=
  defense (by decide) (.cons ⟨(b6,[b10]), by decide, state1⟩ (.cons ⟨(b10,[b6]), by decide, state2⟩ .nil))

private theorem state40 : ¬W [a5, a10] [b5, b10] 1 :=
  trim [5] (by decide) state5

private theorem state41 : ¬W [a6] [b6] 3266 :=
  defense (by decide) (.cons ⟨(b6,[]), by decide, state0⟩ .nil)

private theorem state42 : ¬W [a5, a6] [b5, b6] 5442 :=
  defense (by decide) (.cons ⟨(b5,[b6]), by decide, state41⟩ (.cons ⟨(b6,[b5]), by decide, state5⟩ .nil))

private theorem state43 : ¬W [a5, a6, a10] [b5, b6, b10] 5447 :=
  defense (by decide) (.cons ⟨(b5,[b6, b10]), by decide, state39⟩ (.cons ⟨(b6,[b5, b10]), by decide, state40⟩ (.cons ⟨(b10,[b5, b6]), by decide, state42⟩ .nil)))

private theorem state44 : ¬W [a4, a6, a10] [b4, b6, b10] 3327 :=
  trim [4, 6] (by decide) state25

private theorem state45 : ¬W [a4, a5, a10] [b4, b5, b10] 1 :=
  trim [4] (by decide) state24

private theorem state46 : ¬W [a6] [b6] 3200 :=
  defense (by decide) (.cons ⟨(b6,[]), by decide, state0⟩ .nil)

private theorem state47 : ¬W [a5, a6] [b5, b6] 5376 :=
  defense (by decide) (.cons ⟨(b5,[b6]), by decide, state46⟩ (.cons ⟨(b6,[b5]), by decide, state5⟩ .nil))

private theorem state48 : ¬W [a4, a5] [b4, b5] 1 :=
  trim [4] (by decide) state24

private theorem state49 : ¬W [a4, a5, a6] [b4, b5, b6] 7250 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6]), by decide, state47⟩ (.cons ⟨(b5,[b4, b6]), by decide, state25⟩ (.cons ⟨(b6,[b4, b5]), by decide, state48⟩ .nil)))

private theorem state50 : ¬W [a4, a5, a6, a10] [b4, b5, b6, b10] 7367 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6, b10]), by decide, state43⟩ (.cons ⟨(b5,[b4, b6, b10]), by decide, state44⟩ (.cons ⟨(b6,[b4, b5, b10]), by decide, state45⟩ (.cons ⟨(b10,[b4, b5, b6]), by decide, state49⟩ .nil))))

private theorem state51 : ¬W [a4, a5, a6, a8] [b4, b5, b6, b7] 7250 :=
  trim [4, 5, 6] (by decide) state49

private theorem state52 : ¬W [a4, a5, a6, a8, a10] [b4, b5, b6, b7, b10] 7403 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6, b7, b10]), by decide, state36⟩ (.cons ⟨(b5,[b4, b6, b7, b10]), by decide, state37⟩ (.cons ⟨(b6,[b4, b5, b7, b10]), by decide, state38⟩ (.cons ⟨(b7,[b4, b5, b6, b10]), by decide, state50⟩ (.cons ⟨(b10,[b4, b5, b6, b7]), by decide, state51⟩ .nil)))))

private theorem state53 : ¬W [a6, a10] [b6, b10] 3287 :=
  defense (by decide) (.cons ⟨(b6,[b10]), by decide, state1⟩ (.cons ⟨(b10,[b6]), by decide, state2⟩ .nil))

private theorem state54 : ¬W [a6, a7, a10] [b6, b8, b10] 3287 :=
  trim [6, 9] (by decide) state53

private theorem state55 : ¬W [a5, a7, a10] [b5, b8, b10] 1 :=
  trim [5] (by decide) state5

private theorem state56 : ¬W [a5, a6] [b5, b6] 5359 :=
  defense (by decide) (.cons ⟨(b5,[b6]), by decide, state7⟩ (.cons ⟨(b6,[b5]), by decide, state5⟩ .nil))

private theorem state57 : ¬W [a5, a6, a10] [b5, b6, b10] 5359 :=
  trim [5, 6] (by decide) state56

private theorem state58 : ¬W [a7] [b8] 1 :=
  defense (by decide) (.cons ⟨(b8,[]), by decide, state0⟩ .nil)

private theorem state59 : ¬W [a6, a7] [b6, b8] 3282 :=
  defense (by decide) (.cons ⟨(b6,[b8]), by decide, state58⟩ (.cons ⟨(b8,[b6]), by decide, state41⟩ .nil))

private theorem state60 : ¬W [a5, a7] [b5, b8] 1 :=
  trim [5] (by decide) state5

private theorem state61 : ¬W [a5, a6, a7] [b5, b6, b8] 5458 :=
  defense (by decide) (.cons ⟨(b5,[b6, b8]), by decide, state59⟩ (.cons ⟨(b6,[b5, b8]), by decide, state60⟩ (.cons ⟨(b8,[b5, b6]), by decide, state56⟩ .nil)))

private theorem state62 : ¬W [a5, a6, a7, a10] [b5, b6, b8, b10] 5463 :=
  defense (by decide) (.cons ⟨(b5,[b6, b8, b10]), by decide, state54⟩ (.cons ⟨(b6,[b5, b8, b10]), by decide, state55⟩ (.cons ⟨(b8,[b5, b6, b10]), by decide, state57⟩ (.cons ⟨(b10,[b5, b6, b8]), by decide, state61⟩ .nil))))

private theorem state63 : ¬W [a4, a6, a7, a10] [b4, b6, b8, b10] 3327 :=
  trim [4, 6] (by decide) state25

private theorem state64 : ¬W [a4, a5, a7, a10] [b4, b5, b8, b10] 1 :=
  trim [4] (by decide) state24

private theorem state65 : ¬W [a4, a5, a6, a7] [b4, b5, b6, b8] 7250 :=
  trim [4, 5, 6] (by decide) state49

private theorem state66 : ¬W [a4, a5, a6, a7, a10] [b4, b5, b6, b8, b10] 7383 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6, b8, b10]), by decide, state62⟩ (.cons ⟨(b5,[b4, b6, b8, b10]), by decide, state63⟩ (.cons ⟨(b6,[b4, b5, b8, b10]), by decide, state64⟩ (.cons ⟨(b8,[b4, b5, b6, b10]), by decide, state50⟩ (.cons ⟨(b10,[b4, b5, b6, b8]), by decide, state65⟩ .nil)))))

private theorem state67 : ¬W [a4, a5, a6, a7, a8] [b4, b5, b6, b7, b8] 7250 :=
  trim [4, 5, 6] (by decide) state49

private theorem state68 : ¬W [a4, a5, a6, a7, a8, a10] [b4, b5, b6, b7, b8, b10] 7419 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6, b7, b8, b10]), by decide, state22⟩ (.cons ⟨(b5,[b4, b6, b7, b8, b10]), by decide, state26⟩ (.cons ⟨(b6,[b4, b5, b7, b8, b10]), by decide, state27⟩ (.cons ⟨(b8,[b4, b5, b6, b7, b10]), by decide, state52⟩ (.cons ⟨(b7,[b4, b5, b6, b8, b10]), by decide, state66⟩ (.cons ⟨(b10,[b4, b5, b6, b7, b8]), by decide, state67⟩ .nil))))))

private theorem state69 : ¬W [a2] [b2] 5503 :=
  defense (by decide) (.cons ⟨(b2,[]), by decide, state0⟩ .nil)

private theorem state70 : ¬W [a2, a5, a6, a7, a8, a10] [b2, b5, b6, b7, b8, b10] 5503 :=
  trim [2] (by decide) state69

private theorem state71 : ¬W [a2] [b2] 3327 :=
  defense (by decide) (.cons ⟨(b2,[]), by decide, state0⟩ .nil)

private theorem state72 : ¬W [a2, a4, a6, a7, a8, a10] [b2, b4, b6, b7, b8, b10] 3327 :=
  trim [2] (by decide) state71

private theorem state73 : ¬W [a2] [b2] 1 :=
  defense (by decide) (.cons ⟨(b2,[]), by decide, state0⟩ .nil)

private theorem state74 : ¬W [a2, a4, a5, a7, a8, a10] [b2, b4, b5, b7, b8, b10] 1 :=
  trim [2] (by decide) state73

private theorem state75 : ¬W [a4, a5, a6] [b4, b5, b6] 7168 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6]), by decide, state47⟩ (.cons ⟨(b5,[b4, b6]), by decide, state25⟩ (.cons ⟨(b6,[b4, b5]), by decide, state48⟩ .nil)))

private theorem state76 : ¬W [a2, a5, a6] [b2, b5, b6] 5503 :=
  trim [2] (by decide) state69

private theorem state77 : ¬W [a2, a4, a6] [b2, b4, b6] 3327 :=
  trim [2] (by decide) state71

private theorem state78 : ¬W [a2, a4, a5] [b2, b4, b5] 1 :=
  trim [2] (by decide) state73

private theorem state79 : ¬W [a2, a4, a5, a6] [b2, b4, b5, b6] 8407 :=
  defense (by decide) (.cons ⟨(b2,[b4, b5, b6]), by decide, state75⟩ (.cons ⟨(b4,[b2, b5, b6]), by decide, state76⟩ (.cons ⟨(b5,[b2, b4, b6]), by decide, state77⟩ (.cons ⟨(b6,[b2, b4, b5]), by decide, state78⟩ .nil))))

private theorem state80 : ¬W [a2, a4, a5, a6, a8, a10] [b2, b4, b5, b6, b8, b10] 8407 :=
  trim [2, 4, 5, 6] (by decide) state79

private theorem state81 : ¬W [a2, a4, a5, a6, a7, a10] [b2, b4, b5, b6, b8, b10] 8407 :=
  trim [2, 4, 5, 6] (by decide) state79

private theorem state82 : ¬W [a4, a5, a6] [b4, b5, b6] 7290 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6]), by decide, state47⟩ (.cons ⟨(b5,[b4, b6]), by decide, state25⟩ (.cons ⟨(b6,[b4, b5]), by decide, state48⟩ .nil)))

private theorem state83 : ¬W [a2, a4, a5, a6] [b2, b4, b5, b6] 8786 :=
  defense (by decide) (.cons ⟨(b2,[b4, b5, b6]), by decide, state82⟩ (.cons ⟨(b4,[b2, b5, b6]), by decide, state76⟩ (.cons ⟨(b5,[b2, b4, b6]), by decide, state77⟩ (.cons ⟨(b6,[b2, b4, b5]), by decide, state78⟩ .nil))))

private theorem state84 : ¬W [a2, a4, a5, a6, a7, a8] [b2, b4, b5, b6, b7, b8] 8786 :=
  trim [2, 4, 5, 6] (by decide) state83

private theorem state85 : ¬W [a2, a4, a5, a6, a7, a8, a10] [b2, b4, b5, b6, b7, b8, b10] 8938 :=
  defense (by decide) (.cons ⟨(b2,[b4, b5, b6, b7, b8, b10]), by decide, state68⟩ (.cons ⟨(b4,[b2, b5, b6, b7, b8, b10]), by decide, state70⟩ (.cons ⟨(b5,[b2, b4, b6, b7, b8, b10]), by decide, state72⟩ (.cons ⟨(b6,[b2, b4, b5, b7, b8, b10]), by decide, state74⟩ (.cons ⟨(b7,[b2, b4, b5, b6, b8, b10]), by decide, state80⟩ (.cons ⟨(b7,[b2, b4, b5, b6, b8, b10]), by decide, state81⟩ (.cons ⟨(b10,[b2, b4, b5, b6, b7, b8]), by decide, state84⟩ .nil)))))))

private theorem state86 : ¬W [a2, a3, a4, a5, a6, a7, a8, a10] [b2, b3, b4, b5, b6, b7, b8, b10] 8938 :=
  trim [2, 4, 5, 6, 7, 9] (by decide) state85

private theorem state87 : ¬W [a6] [b6] 767 :=
  defense (by decide) (.cons ⟨(b6,[]), by decide, state0⟩ .nil)

private theorem state88 : ¬W [a1] [b1] 1 :=
  defense (by decide) (.cons ⟨(b1,[]), by decide, state0⟩ .nil)

private theorem state89 : ¬W [a1, a6] [b1, b6] 7419 :=
  defense (by decide) (.cons ⟨(b1,[b6]), by decide, state87⟩ (.cons ⟨(b6,[b1]), by decide, state88⟩ .nil))

private theorem state90 : ¬W [a1, a3, a4, a5, a6, a7, a8, a10] [b1, b3, b4, b5, b6, b7, b8, b10] 7419 :=
  trim [1, 6] (by decide) state89

private theorem state91 : ¬W [a4, a5, a6] [b4, b5, b6] 7208 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6]), by decide, state47⟩ (.cons ⟨(b5,[b4, b6]), by decide, state25⟩ (.cons ⟨(b6,[b4, b5]), by decide, state48⟩ .nil)))

private theorem state92 : ¬W [a2, a4, a5, a6] [b2, b4, b5, b6] 8704 :=
  defense (by decide) (.cons ⟨(b2,[b4, b5, b6]), by decide, state91⟩ (.cons ⟨(b4,[b2, b5, b6]), by decide, state76⟩ (.cons ⟨(b5,[b2, b4, b6]), by decide, state77⟩ (.cons ⟨(b6,[b2, b4, b5]), by decide, state78⟩ .nil))))

private theorem state93 : ¬W [a1, a4, a5, a6] [b1, b4, b5, b6] 7419 :=
  trim [1, 6] (by decide) state89

private theorem state94 : ¬W [a1, a2, a5, a6] [b1, b2, b5, b6] 5503 :=
  trim [2] (by decide) state69

private theorem state95 : ¬W [a1, a2, a4, a6] [b1, b2, b4, b6] 3327 :=
  trim [2] (by decide) state71

private theorem state96 : ¬W [a1, a2, a4, a5] [b1, b2, b4, b5] 1 :=
  trim [1] (by decide) state88

private theorem state97 : ¬W [a1, a2, a4, a5, a6] [b1, b2, b4, b5, b6] 10967 :=
  defense (by decide) (.cons ⟨(b1,[b2, b4, b5, b6]), by decide, state92⟩ (.cons ⟨(b2,[b1, b4, b5, b6]), by decide, state93⟩ (.cons ⟨(b4,[b1, b2, b5, b6]), by decide, state94⟩ (.cons ⟨(b5,[b1, b2, b4, b6]), by decide, state95⟩ (.cons ⟨(b6,[b1, b2, b4, b5]), by decide, state96⟩ .nil)))))

private theorem state98 : ¬W [a1, a2, a4, a5, a6, a7, a8, a10] [b1, b2, b4, b5, b6, b7, b8, b10] 10967 :=
  trim [1, 2, 4, 5, 6] (by decide) state97

private theorem state99 : ¬W [a1, a2, a3, a5, a6, a7, a8, a10] [b1, b2, b3, b5, b6, b7, b8, b10] 5503 :=
  trim [2] (by decide) state69

private theorem state100 : ¬W [a1, a2, a3, a4, a6, a7, a8, a10] [b1, b2, b3, b4, b6, b7, b8, b10] 3327 :=
  trim [2] (by decide) state71

private theorem state101 : ¬W [a1, a2, a3, a4, a5, a7, a8, a10] [b1, b2, b3, b4, b5, b7, b8, b10] 1 :=
  trim [1] (by decide) state88

private theorem state102 : ¬W [a2, a4, a5, a6] [b2, b4, b5, b6] 8192 :=
  defense (by decide) (.cons ⟨(b2,[b4, b5, b6]), by decide, state75⟩ (.cons ⟨(b4,[b2, b5, b6]), by decide, state76⟩ (.cons ⟨(b5,[b2, b4, b6]), by decide, state77⟩ (.cons ⟨(b6,[b2, b4, b5]), by decide, state78⟩ .nil))))

private theorem state103 : ¬W [a1, a2, a4, a5, a6] [b1, b2, b4, b5, b6] 10455 :=
  defense (by decide) (.cons ⟨(b1,[b2, b4, b5, b6]), by decide, state102⟩ (.cons ⟨(b2,[b1, b4, b5, b6]), by decide, state93⟩ (.cons ⟨(b4,[b1, b2, b5, b6]), by decide, state94⟩ (.cons ⟨(b5,[b1, b2, b4, b6]), by decide, state95⟩ (.cons ⟨(b6,[b1, b2, b4, b5]), by decide, state96⟩ .nil)))))

private theorem state104 : ¬W [a1, a2, a3, a4, a5, a6, a8, a10] [b1, b2, b3, b4, b5, b6, b8, b10] 10455 :=
  trim [1, 2, 4, 5, 6] (by decide) state103

private theorem state105 : ¬W [a1, a2, a3, a4, a5, a6, a7, a10] [b1, b2, b3, b4, b5, b6, b8, b10] 10455 :=
  trim [1, 2, 4, 5, 6] (by decide) state103

private theorem state106 : ¬W [a6] [b6] 2303 :=
  defense (by decide) (.cons ⟨(b6,[]), by decide, state0⟩ .nil)

private theorem state107 : ¬W [a5, a6] [b5, b6] 4479 :=
  defense (by decide) (.cons ⟨(b5,[b6]), by decide, state106⟩ (.cons ⟨(b6,[b5]), by decide, state5⟩ .nil))

private theorem state108 : ¬W [a4, a5, a6] [b4, b5, b6] 6871 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6]), by decide, state107⟩ (.cons ⟨(b5,[b4, b6]), by decide, state25⟩ (.cons ⟨(b6,[b4, b5]), by decide, state48⟩ .nil)))

private theorem state109 : ¬W [a5, a6] [b5, b6] 4823 :=
  defense (by decide) (.cons ⟨(b5,[b6]), by decide, state106⟩ (.cons ⟨(b6,[b5]), by decide, state5⟩ .nil))

private theorem state110 : ¬W [a6] [b6] 2775 :=
  defense (by decide) (.cons ⟨(b6,[]), by decide, state0⟩ .nil)

private theorem state111 : ¬W [a3] [b3] 1 :=
  defense (by decide) (.cons ⟨(b3,[]), by decide, state0⟩ .nil)

private theorem state112 : ¬W [a3, a6] [b3, b6] 3322 :=
  defense (by decide) (.cons ⟨(b3,[b6]), by decide, state110⟩ (.cons ⟨(b6,[b3]), by decide, state111⟩ .nil))

private theorem state113 : ¬W [a3, a5] [b3, b5] 1 :=
  trim [3] (by decide) state111

private theorem state114 : ¬W [a3, a5, a6] [b3, b5, b6] 5498 :=
  defense (by decide) (.cons ⟨(b3,[b5, b6]), by decide, state109⟩ (.cons ⟨(b5,[b3, b6]), by decide, state112⟩ (.cons ⟨(b6,[b3, b5]), by decide, state113⟩ .nil)))

private theorem state115 : ¬W [a3, a6] [b3, b6] 3327 :=
  defense (by decide) (.cons ⟨(b3,[b6]), by decide, state110⟩ (.cons ⟨(b6,[b3]), by decide, state111⟩ .nil))

private theorem state116 : ¬W [a3, a4, a6] [b3, b4, b6] 3327 :=
  trim [3, 6] (by decide) state115

private theorem state117 : ¬W [a3, a4, a5] [b3, b4, b5] 1 :=
  trim [3] (by decide) state111

private theorem state118 : ¬W [a3, a4, a5, a6] [b3, b4, b5, b6] 7418 :=
  defense (by decide) (.cons ⟨(b3,[b4, b5, b6]), by decide, state108⟩ (.cons ⟨(b4,[b3, b5, b6]), by decide, state114⟩ (.cons ⟨(b5,[b3, b4, b6]), by decide, state116⟩ (.cons ⟨(b6,[b3, b4, b5]), by decide, state117⟩ .nil))))

private theorem state119 : ¬W [a3, a4, a5, a6, a7, a8] [b3, b4, b5, b6, b7, b8] 7418 :=
  trim [3, 4, 5, 6] (by decide) state118

private theorem state120 : ¬W [a6] [b6] 3268 :=
  defense (by decide) (.cons ⟨(b6,[]), by decide, state0⟩ .nil)

private theorem state121 : ¬W [a6, a7] [b6, b8] 3268 :=
  trim [6] (by decide) state120

private theorem state122 : ¬W [a6, a7, a8] [b6, b7, b8] 3304 :=
  defense (by decide) (.cons ⟨(b6,[b7, b8]), by decide, state13⟩ (.cons ⟨(b7,[b6, b8]), by decide, state15⟩ (.cons ⟨(b7,[b6, b8]), by decide, state121⟩ .nil)))

private theorem state123 : ¬W [a5, a6, a7, a8] [b5, b6, b7, b8] 5480 :=
  defense (by decide) (.cons ⟨(b5,[b6, b7, b8]), by decide, state122⟩ (.cons ⟨(b6,[b5, b7, b8]), by decide, state18⟩ (.cons ⟨(b7,[b5, b6, b8]), by decide, state19⟩ (.cons ⟨(b7,[b5, b6, b8]), by decide, state20⟩ .nil))))

private theorem state124 : ¬W [a4, a6, a7, a8] [b4, b6, b7, b8] 3327 :=
  trim [4, 6] (by decide) state25

private theorem state125 : ¬W [a4, a5, a7, a8] [b4, b5, b7, b8] 1 :=
  trim [4] (by decide) state24

private theorem state126 : ¬W [a5, a6] [b5, b6] 5440 :=
  defense (by decide) (.cons ⟨(b5,[b6]), by decide, state14⟩ (.cons ⟨(b6,[b5]), by decide, state5⟩ .nil))

private theorem state127 : ¬W [a4, a5, a6] [b4, b5, b6] 7360 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6]), by decide, state126⟩ (.cons ⟨(b5,[b4, b6]), by decide, state25⟩ (.cons ⟨(b6,[b4, b5]), by decide, state48⟩ .nil)))

private theorem state128 : ¬W [a4, a5, a6, a8] [b4, b5, b6, b8] 7360 :=
  trim [4, 5, 6] (by decide) state127

private theorem state129 : ¬W [a5, a6] [b5, b6] 5444 :=
  defense (by decide) (.cons ⟨(b5,[b6]), by decide, state120⟩ (.cons ⟨(b6,[b5]), by decide, state5⟩ .nil))

private theorem state130 : ¬W [a4, a5, a6] [b4, b5, b6] 7364 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6]), by decide, state129⟩ (.cons ⟨(b5,[b4, b6]), by decide, state25⟩ (.cons ⟨(b6,[b4, b5]), by decide, state48⟩ .nil)))

private theorem state131 : ¬W [a4, a5, a6, a7] [b4, b5, b6, b8] 7364 :=
  trim [4, 5, 6] (by decide) state130

private theorem state132 : ¬W [a4, a5, a6, a7, a8] [b4, b5, b6, b7, b8] 7400 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6, b7, b8]), by decide, state123⟩ (.cons ⟨(b5,[b4, b6, b7, b8]), by decide, state124⟩ (.cons ⟨(b6,[b4, b5, b7, b8]), by decide, state125⟩ (.cons ⟨(b7,[b4, b5, b6, b8]), by decide, state128⟩ (.cons ⟨(b7,[b4, b5, b6, b8]), by decide, state131⟩ .nil)))))

private theorem state133 : ¬W [a2, a5, a6, a7, a8] [b2, b5, b6, b7, b8] 5503 :=
  trim [2] (by decide) state69

private theorem state134 : ¬W [a2, a4, a6, a7, a8] [b2, b4, b6, b7, b8] 3327 :=
  trim [2] (by decide) state71

private theorem state135 : ¬W [a2, a4, a5, a7, a8] [b2, b4, b5, b7, b8] 1 :=
  trim [2] (by decide) state73

private theorem state136 : ¬W [a2, a4, a5, a6, a8] [b2, b4, b5, b6, b8] 8407 :=
  trim [2, 4, 5, 6] (by decide) state79

private theorem state137 : ¬W [a2, a4, a5, a6, a7] [b2, b4, b5, b6, b8] 8407 :=
  trim [2, 4, 5, 6] (by decide) state79

private theorem state138 : ¬W [a2, a4, a5, a6, a7, a8] [b2, b4, b5, b6, b7, b8] 8896 :=
  defense (by decide) (.cons ⟨(b2,[b4, b5, b6, b7, b8]), by decide, state132⟩ (.cons ⟨(b4,[b2, b5, b6, b7, b8]), by decide, state133⟩ (.cons ⟨(b5,[b2, b4, b6, b7, b8]), by decide, state134⟩ (.cons ⟨(b6,[b2, b4, b5, b7, b8]), by decide, state135⟩ (.cons ⟨(b7,[b2, b4, b5, b6, b8]), by decide, state136⟩ (.cons ⟨(b7,[b2, b4, b5, b6, b8]), by decide, state137⟩ .nil))))))

private theorem state139 : ¬W [a2, a3, a5, a6, a7, a8] [b2, b3, b5, b6, b7, b8] 5503 :=
  trim [2] (by decide) state69

private theorem state140 : ¬W [a2, a3, a4, a6, a7, a8] [b2, b3, b4, b6, b7, b8] 3327 :=
  trim [2] (by decide) state71

private theorem state141 : ¬W [a2, a3, a4, a5, a7, a8] [b2, b3, b4, b5, b7, b8] 1 :=
  trim [2] (by decide) state73

private theorem state142 : ¬W [a2, a3, a4, a5, a6, a8] [b2, b3, b4, b5, b6, b8] 8407 :=
  trim [2, 4, 5, 6] (by decide) state79

private theorem state143 : ¬W [a2, a3, a4, a5, a6, a7] [b2, b3, b4, b5, b6, b8] 8407 :=
  trim [2, 4, 5, 6] (by decide) state79

private theorem state144 : ¬W [a2, a3, a4, a5, a6, a7, a8] [b2, b3, b4, b5, b6, b7, b8] 8914 :=
  defense (by decide) (.cons ⟨(b2,[b3, b4, b5, b6, b7, b8]), by decide, state119⟩ (.cons ⟨(b3,[b2, b4, b5, b6, b7, b8]), by decide, state138⟩ (.cons ⟨(b4,[b2, b3, b5, b6, b7, b8]), by decide, state139⟩ (.cons ⟨(b5,[b2, b3, b4, b6, b7, b8]), by decide, state140⟩ (.cons ⟨(b6,[b2, b3, b4, b5, b7, b8]), by decide, state141⟩ (.cons ⟨(b7,[b2, b3, b4, b5, b6, b8]), by decide, state142⟩ (.cons ⟨(b7,[b2, b3, b4, b5, b6, b8]), by decide, state143⟩ .nil)))))))

private theorem state145 : ¬W [a1, a3, a4, a5, a6, a7, a8] [b1, b3, b4, b5, b6, b7, b8] 7419 :=
  trim [1, 6] (by decide) state89

private theorem state146 : ¬W [a1, a2, a4, a5, a6, a7, a8] [b1, b2, b4, b5, b6, b7, b8] 10967 :=
  trim [1, 2, 4, 5, 6] (by decide) state97

private theorem state147 : ¬W [a1, a2, a3, a5, a6, a7, a8] [b1, b2, b3, b5, b6, b7, b8] 5503 :=
  trim [2] (by decide) state69

private theorem state148 : ¬W [a1, a2, a3, a4, a6, a7, a8] [b1, b2, b3, b4, b6, b7, b8] 3327 :=
  trim [2] (by decide) state71

private theorem state149 : ¬W [a1, a2, a3, a4, a5, a7, a8] [b1, b2, b3, b4, b5, b7, b8] 1 :=
  trim [1] (by decide) state88

private theorem state150 : ¬W [a1, a2, a3, a4, a5, a6, a8] [b1, b2, b3, b4, b5, b6, b8] 10455 :=
  trim [1, 2, 4, 5, 6] (by decide) state103

private theorem state151 : ¬W [a1, a2, a3, a4, a5, a6, a7] [b1, b2, b3, b4, b5, b6, b8] 10455 :=
  trim [1, 2, 4, 5, 6] (by decide) state103

private theorem state152 : ¬W [a1, a2, a3, a4, a5, a6, a7, a8] [b1, b2, b3, b4, b5, b6, b7, b8] 11090 :=
  defense (by decide) (.cons ⟨(b1,[b2, b3, b4, b5, b6, b7, b8]), by decide, state144⟩ (.cons ⟨(b2,[b1, b3, b4, b5, b6, b7, b8]), by decide, state145⟩ (.cons ⟨(b3,[b1, b2, b4, b5, b6, b7, b8]), by decide, state146⟩ (.cons ⟨(b4,[b1, b2, b3, b5, b6, b7, b8]), by decide, state147⟩ (.cons ⟨(b5,[b1, b2, b3, b4, b6, b7, b8]), by decide, state148⟩ (.cons ⟨(b6,[b1, b2, b3, b4, b5, b7, b8]), by decide, state149⟩ (.cons ⟨(b7,[b1, b2, b3, b4, b5, b6, b8]), by decide, state150⟩ (.cons ⟨(b7,[b1, b2, b3, b4, b5, b6, b8]), by decide, state151⟩ .nil))))))))

private theorem state153 : ¬W [a1, a2, a3, a4, a5, a6, a7, a8, a10] [b1, b2, b3, b4, b5, b6, b7, b8, b10] 11114 :=
  defense (by decide) (.cons ⟨(b1,[b2, b3, b4, b5, b6, b7, b8, b10]), by decide, state86⟩ (.cons ⟨(b2,[b1, b3, b4, b5, b6, b7, b8, b10]), by decide, state90⟩ (.cons ⟨(b3,[b1, b2, b4, b5, b6, b7, b8, b10]), by decide, state98⟩ (.cons ⟨(b4,[b1, b2, b3, b5, b6, b7, b8, b10]), by decide, state99⟩ (.cons ⟨(b5,[b1, b2, b3, b4, b6, b7, b8, b10]), by decide, state100⟩ (.cons ⟨(b6,[b1, b2, b3, b4, b5, b7, b8, b10]), by decide, state101⟩ (.cons ⟨(b7,[b1, b2, b3, b4, b5, b6, b8, b10]), by decide, state104⟩ (.cons ⟨(b7,[b1, b2, b3, b4, b5, b6, b8, b10]), by decide, state105⟩ (.cons ⟨(b10,[b1, b2, b3, b4, b5, b6, b7, b8]), by decide, state152⟩ .nil)))))))))

private theorem state154 : ¬W [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10] 11114 :=
  trim [1, 2, 3, 4, 5, 6, 7, 9] (by decide) state153

private theorem state155 : ¬W [a5] [b5] 2943 :=
  defense (by decide) (.cons ⟨(b5,[]), by decide, state0⟩ .nil)

private theorem state156 : ¬W [a0] [b0] 3327 :=
  defense (by decide) (.cons ⟨(b0,[]), by decide, state0⟩ .nil)

private theorem state157 : ¬W [a0, a5] [b0, b5] 7419 :=
  defense (by decide) (.cons ⟨(b0,[b5]), by decide, state155⟩ (.cons ⟨(b5,[b0]), by decide, state156⟩ .nil))

private theorem state158 : ¬W [a0, a4, a5, a6] [b0, b4, b5, b6] 7419 :=
  trim [0, 5] (by decide) state157

private theorem state159 : ¬W [a0, a2, a5, a6] [b0, b2, b5, b6] 5503 :=
  trim [2] (by decide) state69

private theorem state160 : ¬W [a0, a2, a4, a6] [b0, b2, b4, b6] 3327 :=
  trim [0] (by decide) state156

private theorem state161 : ¬W [a0] [b0] 1 :=
  defense (by decide) (.cons ⟨(b0,[]), by decide, state0⟩ .nil)

private theorem state162 : ¬W [a0, a2, a4, a5] [b0, b2, b4, b5] 1 :=
  trim [0] (by decide) state161

private theorem state163 : ¬W [a0, a2, a4, a5, a6] [b0, b2, b4, b5, b6] 8959 :=
  defense (by decide) (.cons ⟨(b0,[b2, b4, b5, b6]), by decide, state102⟩ (.cons ⟨(b2,[b0, b4, b5, b6]), by decide, state158⟩ (.cons ⟨(b4,[b0, b2, b5, b6]), by decide, state159⟩ (.cons ⟨(b5,[b0, b2, b4, b6]), by decide, state160⟩ (.cons ⟨(b6,[b0, b2, b4, b5]), by decide, state162⟩ .nil)))))

private theorem state164 : ¬W [a0, a2, a3, a4, a5, a6, a7, a8, a9, a10] [b0, b2, b3, b4, b5, b6, b7, b8, b9, b10] 8959 :=
  trim [0, 2, 4, 5, 6] (by decide) state163

private theorem state165 : ¬W [a0, a1, a3, a4, a5, a6, a7, a8, a9, a10] [b0, b1, b3, b4, b5, b6, b7, b8, b9, b10] 7419 :=
  trim [0, 5] (by decide) state157

private theorem state166 : ¬W [a9] [b9] 1 :=
  defense (by decide) (.cons ⟨(b9,[]), by decide, state0⟩ .nil)

private theorem state167 : ¬W [a6] [b6] 3178 :=
  defense (by decide) (.cons ⟨(b6,[]), by decide, state0⟩ .nil)

private theorem state168 : ¬W [a6, a9] [b6, b9] 3322 :=
  defense (by decide) (.cons ⟨(b6,[b9]), by decide, state166⟩ (.cons ⟨(b9,[b6]), by decide, state167⟩ .nil))

private theorem state169 : ¬W [a6, a7, a8, a9] [b6, b7, b8, b9] 3322 :=
  trim [6, 8] (by decide) state168

private theorem state170 : ¬W [a5, a7, a8, a9] [b5, b7, b8, b9] 1 :=
  trim [5] (by decide) state5

private theorem state171 : ¬W [a5, a6, a8, a9] [b5, b6, b8, b9] 5335 :=
  trim [5, 6] (by decide) state8

private theorem state172 : ¬W [a5, a6, a7, a9] [b5, b6, b8, b9] 5335 :=
  trim [5, 6] (by decide) state8

private theorem state173 : ¬W [a6, a8] [b6, b8] 3266 :=
  trim [6] (by decide) state41

private theorem state174 : ¬W [a6, a7] [b6, b8] 3270 :=
  defense (by decide) (.cons ⟨(b6,[b8]), by decide, state58⟩ (.cons ⟨(b8,[b6]), by decide, state14⟩ .nil))

private theorem state175 : ¬W [a6, a7, a8] [b6, b7, b8] 3306 :=
  defense (by decide) (.cons ⟨(b6,[b7, b8]), by decide, state13⟩ (.cons ⟨(b7,[b6, b8]), by decide, state173⟩ (.cons ⟨(b7,[b6, b8]), by decide, state174⟩ .nil)))

private theorem state176 : ¬W [a5, a6, a7, a8] [b5, b6, b7, b8] 5482 :=
  defense (by decide) (.cons ⟨(b5,[b6, b7, b8]), by decide, state175⟩ (.cons ⟨(b6,[b5, b7, b8]), by decide, state18⟩ (.cons ⟨(b7,[b5, b6, b8]), by decide, state19⟩ (.cons ⟨(b7,[b5, b6, b8]), by decide, state20⟩ .nil))))

private theorem state177 : ¬W [a5, a6, a7, a8, a9] [b5, b6, b7, b8, b9] 5498 :=
  defense (by decide) (.cons ⟨(b5,[b6, b7, b8, b9]), by decide, state169⟩ (.cons ⟨(b6,[b5, b7, b8, b9]), by decide, state170⟩ (.cons ⟨(b7,[b5, b6, b8, b9]), by decide, state171⟩ (.cons ⟨(b7,[b5, b6, b8, b9]), by decide, state172⟩ (.cons ⟨(b9,[b5, b6, b7, b8]), by decide, state176⟩ .nil)))))

private theorem state178 : ¬W [a4, a6, a7, a8, a9] [b4, b6, b7, b8, b9] 3327 :=
  trim [4, 6] (by decide) state25

private theorem state179 : ¬W [a4, a5, a7, a8, a9] [b4, b5, b7, b8, b9] 1 :=
  trim [4] (by decide) state24

private theorem state180 : ¬W [a6, a9] [b6, b9] 3282 :=
  defense (by decide) (.cons ⟨(b6,[b9]), by decide, state166⟩ (.cons ⟨(b9,[b6]), by decide, state167⟩ .nil))

private theorem state181 : ¬W [a6, a8, a9] [b6, b8, b9] 3282 :=
  trim [6, 8] (by decide) state180

private theorem state182 : ¬W [a5, a8, a9] [b5, b8, b9] 1 :=
  trim [5] (by decide) state5

private theorem state183 : ¬W [a5, a6, a9] [b5, b6, b9] 5359 :=
  trim [5, 6] (by decide) state56

private theorem state184 : ¬W [a8] [b8] 1 :=
  defense (by decide) (.cons ⟨(b8,[]), by decide, state0⟩ .nil)

private theorem state185 : ¬W [a6, a8] [b6, b8] 3274 :=
  defense (by decide) (.cons ⟨(b6,[b8]), by decide, state184⟩ (.cons ⟨(b8,[b6]), by decide, state14⟩ .nil))

private theorem state186 : ¬W [a5, a8] [b5, b8] 1 :=
  trim [5] (by decide) state5

private theorem state187 : ¬W [a5, a6, a8] [b5, b6, b8] 5450 :=
  defense (by decide) (.cons ⟨(b5,[b6, b8]), by decide, state185⟩ (.cons ⟨(b6,[b5, b8]), by decide, state186⟩ (.cons ⟨(b8,[b5, b6]), by decide, state56⟩ .nil)))

private theorem state188 : ¬W [a5, a6, a8, a9] [b5, b6, b8, b9] 5458 :=
  defense (by decide) (.cons ⟨(b5,[b6, b8, b9]), by decide, state181⟩ (.cons ⟨(b6,[b5, b8, b9]), by decide, state182⟩ (.cons ⟨(b8,[b5, b6, b9]), by decide, state183⟩ (.cons ⟨(b9,[b5, b6, b8]), by decide, state187⟩ .nil))))

private theorem state189 : ¬W [a4, a6, a8, a9] [b4, b6, b8, b9] 3327 :=
  trim [4, 6] (by decide) state25

private theorem state190 : ¬W [a4, a5, a8, a9] [b4, b5, b8, b9] 1 :=
  trim [4] (by decide) state24

private theorem state191 : ¬W [a6, a9] [b6, b9] 3270 :=
  defense (by decide) (.cons ⟨(b6,[b9]), by decide, state166⟩ (.cons ⟨(b9,[b6]), by decide, state167⟩ .nil))

private theorem state192 : ¬W [a5, a9] [b5, b9] 1 :=
  trim [5] (by decide) state5

private theorem state193 : ¬W [a5, a6, a9] [b5, b6, b9] 5446 :=
  defense (by decide) (.cons ⟨(b5,[b6, b9]), by decide, state191⟩ (.cons ⟨(b6,[b5, b9]), by decide, state192⟩ (.cons ⟨(b9,[b5, b6]), by decide, state42⟩ .nil)))

private theorem state194 : ¬W [a4, a6, a9] [b4, b6, b9] 3327 :=
  trim [4, 6] (by decide) state25

private theorem state195 : ¬W [a4, a5, a9] [b4, b5, b9] 1 :=
  trim [4] (by decide) state24

private theorem state196 : ¬W [a4, a5, a6] [b4, b5, b6] 7274 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6]), by decide, state47⟩ (.cons ⟨(b5,[b4, b6]), by decide, state25⟩ (.cons ⟨(b6,[b4, b5]), by decide, state48⟩ .nil)))

private theorem state197 : ¬W [a4, a5, a6, a9] [b4, b5, b6, b9] 7366 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6, b9]), by decide, state193⟩ (.cons ⟨(b5,[b4, b6, b9]), by decide, state194⟩ (.cons ⟨(b6,[b4, b5, b9]), by decide, state195⟩ (.cons ⟨(b9,[b4, b5, b6]), by decide, state196⟩ .nil))))

private theorem state198 : ¬W [a4, a5, a6, a8] [b4, b5, b6, b8] 7274 :=
  trim [4, 5, 6] (by decide) state196

private theorem state199 : ¬W [a4, a5, a6, a8, a9] [b4, b5, b6, b8, b9] 7378 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6, b8, b9]), by decide, state188⟩ (.cons ⟨(b5,[b4, b6, b8, b9]), by decide, state189⟩ (.cons ⟨(b6,[b4, b5, b8, b9]), by decide, state190⟩ (.cons ⟨(b8,[b4, b5, b6, b9]), by decide, state197⟩ (.cons ⟨(b9,[b4, b5, b6, b8]), by decide, state198⟩ .nil)))))

private theorem state200 : ¬W [a6, a9] [b6, b9] 3286 :=
  defense (by decide) (.cons ⟨(b6,[b9]), by decide, state166⟩ (.cons ⟨(b9,[b6]), by decide, state167⟩ .nil))

private theorem state201 : ¬W [a6, a7, a9] [b6, b8, b9] 3286 :=
  trim [6, 8] (by decide) state200

private theorem state202 : ¬W [a5, a7, a9] [b5, b8, b9] 1 :=
  trim [5] (by decide) state5

private theorem state203 : ¬W [a6, a7] [b6, b8] 3274 :=
  defense (by decide) (.cons ⟨(b6,[b8]), by decide, state58⟩ (.cons ⟨(b8,[b6]), by decide, state14⟩ .nil))

private theorem state204 : ¬W [a5, a6, a7] [b5, b6, b8] 5450 :=
  defense (by decide) (.cons ⟨(b5,[b6, b8]), by decide, state203⟩ (.cons ⟨(b6,[b5, b8]), by decide, state60⟩ (.cons ⟨(b8,[b5, b6]), by decide, state56⟩ .nil)))

private theorem state205 : ¬W [a5, a6, a7, a9] [b5, b6, b8, b9] 5462 :=
  defense (by decide) (.cons ⟨(b5,[b6, b8, b9]), by decide, state201⟩ (.cons ⟨(b6,[b5, b8, b9]), by decide, state202⟩ (.cons ⟨(b8,[b5, b6, b9]), by decide, state183⟩ (.cons ⟨(b9,[b5, b6, b8]), by decide, state204⟩ .nil))))

private theorem state206 : ¬W [a4, a6, a7, a9] [b4, b6, b8, b9] 3327 :=
  trim [4, 6] (by decide) state25

private theorem state207 : ¬W [a4, a5, a7, a9] [b4, b5, b8, b9] 1 :=
  trim [4] (by decide) state24

private theorem state208 : ¬W [a4, a5, a6, a7] [b4, b5, b6, b8] 7274 :=
  trim [4, 5, 6] (by decide) state196

private theorem state209 : ¬W [a4, a5, a6, a7, a9] [b4, b5, b6, b8, b9] 7382 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6, b8, b9]), by decide, state205⟩ (.cons ⟨(b5,[b4, b6, b8, b9]), by decide, state206⟩ (.cons ⟨(b6,[b4, b5, b8, b9]), by decide, state207⟩ (.cons ⟨(b8,[b4, b5, b6, b9]), by decide, state197⟩ (.cons ⟨(b9,[b4, b5, b6, b8]), by decide, state208⟩ .nil)))))

private theorem state210 : ¬W [a4, a5, a6, a7, a8] [b4, b5, b6, b7, b8] 7274 :=
  trim [4, 5, 6] (by decide) state196

private theorem state211 : ¬W [a4, a5, a6, a7, a8, a9] [b4, b5, b6, b7, b8, b9] 7418 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6, b7, b8, b9]), by decide, state177⟩ (.cons ⟨(b5,[b4, b6, b7, b8, b9]), by decide, state178⟩ (.cons ⟨(b6,[b4, b5, b7, b8, b9]), by decide, state179⟩ (.cons ⟨(b7,[b4, b5, b6, b8, b9]), by decide, state199⟩ (.cons ⟨(b7,[b4, b5, b6, b8, b9]), by decide, state209⟩ (.cons ⟨(b9,[b4, b5, b6, b7, b8]), by decide, state210⟩ .nil))))))

private theorem state212 : ¬W [a2, a5, a6, a7, a8, a9] [b2, b5, b6, b7, b8, b9] 5503 :=
  trim [2] (by decide) state69

private theorem state213 : ¬W [a2, a4, a6, a7, a8, a9] [b2, b4, b6, b7, b8, b9] 3327 :=
  trim [2] (by decide) state71

private theorem state214 : ¬W [a2, a4, a5, a7, a8, a9] [b2, b4, b5, b7, b8, b9] 1 :=
  trim [2] (by decide) state73

private theorem state215 : ¬W [a2, a4, a5, a6, a8, a9] [b2, b4, b5, b6, b8, b9] 8407 :=
  trim [2, 4, 5, 6] (by decide) state79

private theorem state216 : ¬W [a2, a4, a5, a6, a7, a9] [b2, b4, b5, b6, b8, b9] 8407 :=
  trim [2, 4, 5, 6] (by decide) state79

private theorem state217 : ¬W [a4, a5, a6] [b4, b5, b6] 7291 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6]), by decide, state47⟩ (.cons ⟨(b5,[b4, b6]), by decide, state25⟩ (.cons ⟨(b6,[b4, b5]), by decide, state48⟩ .nil)))

private theorem state218 : ¬W [a2, a4, a5, a6] [b2, b4, b5, b6] 8810 :=
  defense (by decide) (.cons ⟨(b2,[b4, b5, b6]), by decide, state217⟩ (.cons ⟨(b4,[b2, b5, b6]), by decide, state76⟩ (.cons ⟨(b5,[b2, b4, b6]), by decide, state77⟩ (.cons ⟨(b6,[b2, b4, b5]), by decide, state78⟩ .nil))))

private theorem state219 : ¬W [a2, a4, a5, a6, a7, a8] [b2, b4, b5, b6, b7, b8] 8810 :=
  trim [2, 4, 5, 6] (by decide) state218

private theorem state220 : ¬W [a2, a4, a5, a6, a7, a8, a9] [b2, b4, b5, b6, b7, b8, b9] 8914 :=
  defense (by decide) (.cons ⟨(b2,[b4, b5, b6, b7, b8, b9]), by decide, state211⟩ (.cons ⟨(b4,[b2, b5, b6, b7, b8, b9]), by decide, state212⟩ (.cons ⟨(b5,[b2, b4, b6, b7, b8, b9]), by decide, state213⟩ (.cons ⟨(b6,[b2, b4, b5, b7, b8, b9]), by decide, state214⟩ (.cons ⟨(b7,[b2, b4, b5, b6, b8, b9]), by decide, state215⟩ (.cons ⟨(b7,[b2, b4, b5, b6, b8, b9]), by decide, state216⟩ (.cons ⟨(b9,[b2, b4, b5, b6, b7, b8]), by decide, state219⟩ .nil)))))))

private theorem state221 : ¬W [a1, a4, a5, a6, a7, a8, a9] [b1, b4, b5, b6, b7, b8, b9] 7419 :=
  trim [1, 6] (by decide) state89

private theorem state222 : ¬W [a1, a2, a5, a6, a7, a8, a9] [b1, b2, b5, b6, b7, b8, b9] 5503 :=
  trim [2] (by decide) state69

private theorem state223 : ¬W [a1, a2, a4, a6, a7, a8, a9] [b1, b2, b4, b6, b7, b8, b9] 3327 :=
  trim [2] (by decide) state71

private theorem state224 : ¬W [a1, a2, a4, a5, a7, a8, a9] [b1, b2, b4, b5, b7, b8, b9] 1 :=
  trim [1] (by decide) state88

private theorem state225 : ¬W [a1, a2, a4, a5, a6, a8, a9] [b1, b2, b4, b5, b6, b8, b9] 10455 :=
  trim [1, 2, 4, 5, 6] (by decide) state103

private theorem state226 : ¬W [a1, a2, a4, a5, a6, a7, a9] [b1, b2, b4, b5, b6, b8, b9] 10455 :=
  trim [1, 2, 4, 5, 6] (by decide) state103

private theorem state227 : ¬W [a6] [b6] 3267 :=
  defense (by decide) (.cons ⟨(b6,[]), by decide, state0⟩ .nil)

private theorem state228 : ¬W [a6, a8] [b6, b8] 3267 :=
  trim [6] (by decide) state227

private theorem state229 : ¬W [a6, a7] [b6, b8] 3271 :=
  defense (by decide) (.cons ⟨(b6,[b8]), by decide, state58⟩ (.cons ⟨(b8,[b6]), by decide, state14⟩ .nil))

private theorem state230 : ¬W [a6, a7, a8] [b6, b7, b8] 3307 :=
  defense (by decide) (.cons ⟨(b6,[b7, b8]), by decide, state13⟩ (.cons ⟨(b7,[b6, b8]), by decide, state228⟩ (.cons ⟨(b7,[b6, b8]), by decide, state229⟩ .nil)))

private theorem state231 : ¬W [a5, a6, a7, a8] [b5, b6, b7, b8] 5483 :=
  defense (by decide) (.cons ⟨(b5,[b6, b7, b8]), by decide, state230⟩ (.cons ⟨(b6,[b5, b7, b8]), by decide, state18⟩ (.cons ⟨(b7,[b5, b6, b8]), by decide, state19⟩ (.cons ⟨(b7,[b5, b6, b8]), by decide, state20⟩ .nil))))

private theorem state232 : ¬W [a5, a6] [b5, b6] 5443 :=
  defense (by decide) (.cons ⟨(b5,[b6]), by decide, state227⟩ (.cons ⟨(b6,[b5]), by decide, state5⟩ .nil))

private theorem state233 : ¬W [a4, a5, a6] [b4, b5, b6] 7363 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6]), by decide, state232⟩ (.cons ⟨(b5,[b4, b6]), by decide, state25⟩ (.cons ⟨(b6,[b4, b5]), by decide, state48⟩ .nil)))

private theorem state234 : ¬W [a4, a5, a6, a8] [b4, b5, b6, b8] 7363 :=
  trim [4, 5, 6] (by decide) state233

private theorem state235 : ¬W [a5, a6, a7] [b5, b6, b8] 5447 :=
  defense (by decide) (.cons ⟨(b5,[b6, b8]), by decide, state229⟩ (.cons ⟨(b6,[b5, b8]), by decide, state60⟩ (.cons ⟨(b8,[b5, b6]), by decide, state56⟩ .nil)))

private theorem state236 : ¬W [a4, a6, a7] [b4, b6, b8] 3327 :=
  trim [4, 6] (by decide) state25

private theorem state237 : ¬W [a4, a5, a7] [b4, b5, b8] 1 :=
  trim [4] (by decide) state24

private theorem state238 : ¬W [a4, a5, a6, a7] [b4, b5, b6, b8] 7367 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6, b8]), by decide, state235⟩ (.cons ⟨(b5,[b4, b6, b8]), by decide, state236⟩ (.cons ⟨(b6,[b4, b5, b8]), by decide, state237⟩ (.cons ⟨(b8,[b4, b5, b6]), by decide, state127⟩ .nil))))

private theorem state239 : ¬W [a4, a5, a6, a7, a8] [b4, b5, b6, b7, b8] 7403 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6, b7, b8]), by decide, state231⟩ (.cons ⟨(b5,[b4, b6, b7, b8]), by decide, state124⟩ (.cons ⟨(b6,[b4, b5, b7, b8]), by decide, state125⟩ (.cons ⟨(b7,[b4, b5, b6, b8]), by decide, state234⟩ (.cons ⟨(b7,[b4, b5, b6, b8]), by decide, state238⟩ .nil)))))

private theorem state240 : ¬W [a2, a4, a5, a6, a7, a8] [b2, b4, b5, b6, b7, b8] 8906 :=
  defense (by decide) (.cons ⟨(b2,[b4, b5, b6, b7, b8]), by decide, state239⟩ (.cons ⟨(b4,[b2, b5, b6, b7, b8]), by decide, state133⟩ (.cons ⟨(b5,[b2, b4, b6, b7, b8]), by decide, state134⟩ (.cons ⟨(b6,[b2, b4, b5, b7, b8]), by decide, state135⟩ (.cons ⟨(b7,[b2, b4, b5, b6, b8]), by decide, state136⟩ (.cons ⟨(b7,[b2, b4, b5, b6, b8]), by decide, state137⟩ .nil))))))

private theorem state241 : ¬W [a1, a4, a5, a6, a7, a8] [b1, b4, b5, b6, b7, b8] 7419 :=
  trim [1, 6] (by decide) state89

private theorem state242 : ¬W [a1, a2, a5, a6, a7, a8] [b1, b2, b5, b6, b7, b8] 5503 :=
  trim [2] (by decide) state69

private theorem state243 : ¬W [a1, a2, a4, a6, a7, a8] [b1, b2, b4, b6, b7, b8] 3327 :=
  trim [2] (by decide) state71

private theorem state244 : ¬W [a1, a2, a4, a5, a7, a8] [b1, b2, b4, b5, b7, b8] 1 :=
  trim [1] (by decide) state88

private theorem state245 : ¬W [a1, a2, a4, a5, a6, a8] [b1, b2, b4, b5, b6, b8] 10455 :=
  trim [1, 2, 4, 5, 6] (by decide) state103

private theorem state246 : ¬W [a1, a2, a4, a5, a6, a7] [b1, b2, b4, b5, b6, b8] 10455 :=
  trim [1, 2, 4, 5, 6] (by decide) state103

private theorem state247 : ¬W [a1, a2, a4, a5, a6, a7, a8] [b1, b2, b4, b5, b6, b7, b8] 11082 :=
  defense (by decide) (.cons ⟨(b1,[b2, b4, b5, b6, b7, b8]), by decide, state240⟩ (.cons ⟨(b2,[b1, b4, b5, b6, b7, b8]), by decide, state241⟩ (.cons ⟨(b4,[b1, b2, b5, b6, b7, b8]), by decide, state242⟩ (.cons ⟨(b5,[b1, b2, b4, b6, b7, b8]), by decide, state243⟩ (.cons ⟨(b6,[b1, b2, b4, b5, b7, b8]), by decide, state244⟩ (.cons ⟨(b7,[b1, b2, b4, b5, b6, b8]), by decide, state245⟩ (.cons ⟨(b7,[b1, b2, b4, b5, b6, b8]), by decide, state246⟩ .nil)))))))

private theorem state248 : ¬W [a1, a2, a4, a5, a6, a7, a8, a9] [b1, b2, b4, b5, b6, b7, b8, b9] 11090 :=
  defense (by decide) (.cons ⟨(b1,[b2, b4, b5, b6, b7, b8, b9]), by decide, state220⟩ (.cons ⟨(b2,[b1, b4, b5, b6, b7, b8, b9]), by decide, state221⟩ (.cons ⟨(b4,[b1, b2, b5, b6, b7, b8, b9]), by decide, state222⟩ (.cons ⟨(b5,[b1, b2, b4, b6, b7, b8, b9]), by decide, state223⟩ (.cons ⟨(b6,[b1, b2, b4, b5, b7, b8, b9]), by decide, state224⟩ (.cons ⟨(b7,[b1, b2, b4, b5, b6, b8, b9]), by decide, state225⟩ (.cons ⟨(b7,[b1, b2, b4, b5, b6, b8, b9]), by decide, state226⟩ (.cons ⟨(b9,[b1, b2, b4, b5, b6, b7, b8]), by decide, state247⟩ .nil))))))))

private theorem state249 : ¬W [a0, a2, a4, a5, a6, a7, a8, a9] [b0, b2, b4, b5, b6, b7, b8, b9] 8959 :=
  trim [0, 2, 4, 5, 6] (by decide) state163

private theorem state250 : ¬W [a0, a1, a4, a5, a6, a7, a8, a9] [b0, b1, b4, b5, b6, b7, b8, b9] 7419 :=
  trim [0, 5] (by decide) state157

private theorem state251 : ¬W [a0, a1, a2, a5, a6, a7, a8, a9] [b0, b1, b2, b5, b6, b7, b8, b9] 5503 :=
  trim [2] (by decide) state69

private theorem state252 : ¬W [a0, a1, a2, a4, a6, a7, a8, a9] [b0, b1, b2, b4, b6, b7, b8, b9] 3327 :=
  trim [0] (by decide) state156

private theorem state253 : ¬W [a0, a1, a2, a4, a5, a7, a8, a9] [b0, b1, b2, b4, b5, b7, b8, b9] 1 :=
  trim [0] (by decide) state161

private theorem state254 : ¬W [a1, a2, a4, a5, a6] [b1, b2, b4, b5, b6] 10583 :=
  defense (by decide) (.cons ⟨(b1,[b2, b4, b5, b6]), by decide, state79⟩ (.cons ⟨(b2,[b1, b4, b5, b6]), by decide, state93⟩ (.cons ⟨(b4,[b1, b2, b5, b6]), by decide, state94⟩ (.cons ⟨(b5,[b1, b2, b4, b6]), by decide, state95⟩ (.cons ⟨(b6,[b1, b2, b4, b5]), by decide, state96⟩ .nil)))))

private theorem state255 : ¬W [a0, a1, a4, a5, a6] [b0, b1, b4, b5, b6] 7419 :=
  trim [0, 5] (by decide) state157

private theorem state256 : ¬W [a0, a1, a2, a5, a6] [b0, b1, b2, b5, b6] 5503 :=
  trim [2] (by decide) state69

private theorem state257 : ¬W [a0, a1, a2, a4, a6] [b0, b1, b2, b4, b6] 3327 :=
  trim [0] (by decide) state156

private theorem state258 : ¬W [a0, a1, a2, a4, a5] [b0, b1, b2, b4, b5] 1 :=
  trim [0] (by decide) state161

private theorem state259 : ¬W [a0, a1, a2, a4, a5, a6] [b0, b1, b2, b4, b5, b6] 12503 :=
  defense (by decide) (.cons ⟨(b0,[b1, b2, b4, b5, b6]), by decide, state254⟩ (.cons ⟨(b1,[b0, b2, b4, b5, b6]), by decide, state163⟩ (.cons ⟨(b2,[b0, b1, b4, b5, b6]), by decide, state255⟩ (.cons ⟨(b4,[b0, b1, b2, b5, b6]), by decide, state256⟩ (.cons ⟨(b5,[b0, b1, b2, b4, b6]), by decide, state257⟩ (.cons ⟨(b6,[b0, b1, b2, b4, b5]), by decide, state258⟩ .nil))))))

private theorem state260 : ¬W [a0, a1, a2, a4, a5, a6, a8, a9] [b0, b1, b2, b4, b5, b6, b8, b9] 12503 :=
  trim [0, 1, 2, 4, 5, 6] (by decide) state259

private theorem state261 : ¬W [a0, a1, a2, a4, a5, a6, a7, a9] [b0, b1, b2, b4, b5, b6, b8, b9] 12503 :=
  trim [0, 1, 2, 4, 5, 6] (by decide) state259

private theorem state262 : ¬W [a6] [b6] 3240 :=
  defense (by decide) (.cons ⟨(b6,[]), by decide, state0⟩ .nil)

private theorem state263 : ¬W [a5, a6] [b5, b6] 5416 :=
  defense (by decide) (.cons ⟨(b5,[b6]), by decide, state262⟩ (.cons ⟨(b6,[b5]), by decide, state5⟩ .nil))

private theorem state264 : ¬W [a4, a5, a6] [b4, b5, b6] 7336 :=
  defense (by decide) (.cons ⟨(b4,[b5, b6]), by decide, state263⟩ (.cons ⟨(b5,[b4, b6]), by decide, state25⟩ (.cons ⟨(b6,[b4, b5]), by decide, state48⟩ .nil)))

private theorem state265 : ¬W [a2, a4, a5, a6] [b2, b4, b5, b6] 8832 :=
  defense (by decide) (.cons ⟨(b2,[b4, b5, b6]), by decide, state264⟩ (.cons ⟨(b4,[b2, b5, b6]), by decide, state76⟩ (.cons ⟨(b5,[b2, b4, b6]), by decide, state77⟩ (.cons ⟨(b6,[b2, b4, b5]), by decide, state78⟩ .nil))))

private theorem state266 : ¬W [a1, a2, a4, a5, a6] [b1, b2, b4, b5, b6] 11008 :=
  defense (by decide) (.cons ⟨(b1,[b2, b4, b5, b6]), by decide, state265⟩ (.cons ⟨(b2,[b1, b4, b5, b6]), by decide, state93⟩ (.cons ⟨(b4,[b1, b2, b5, b6]), by decide, state94⟩ (.cons ⟨(b5,[b1, b2, b4, b6]), by decide, state95⟩ (.cons ⟨(b6,[b1, b2, b4, b5]), by decide, state96⟩ .nil)))))

private theorem state267 : ¬W [a0, a1, a2, a4, a5, a6] [b0, b1, b2, b4, b5, b6] 12906 :=
  defense (by decide) (.cons ⟨(b0,[b1, b2, b4, b5, b6]), by decide, state266⟩ (.cons ⟨(b1,[b0, b2, b4, b5, b6]), by decide, state163⟩ (.cons ⟨(b2,[b0, b1, b4, b5, b6]), by decide, state255⟩ (.cons ⟨(b4,[b0, b1, b2, b5, b6]), by decide, state256⟩ (.cons ⟨(b5,[b0, b1, b2, b4, b6]), by decide, state257⟩ (.cons ⟨(b6,[b0, b1, b2, b4, b5]), by decide, state258⟩ .nil))))))

private theorem state268 : ¬W [a0, a1, a2, a4, a5, a6, a7, a8] [b0, b1, b2, b4, b5, b6, b7, b8] 12906 :=
  trim [0, 1, 2, 4, 5, 6] (by decide) state267

private theorem state269 : ¬W [a0, a1, a2, a4, a5, a6, a7, a8, a9] [b0, b1, b2, b4, b5, b6, b7, b8, b9] 13010 :=
  defense (by decide) (.cons ⟨(b0,[b1, b2, b4, b5, b6, b7, b8, b9]), by decide, state248⟩ (.cons ⟨(b1,[b0, b2, b4, b5, b6, b7, b8, b9]), by decide, state249⟩ (.cons ⟨(b2,[b0, b1, b4, b5, b6, b7, b8, b9]), by decide, state250⟩ (.cons ⟨(b4,[b0, b1, b2, b5, b6, b7, b8, b9]), by decide, state251⟩ (.cons ⟨(b5,[b0, b1, b2, b4, b6, b7, b8, b9]), by decide, state252⟩ (.cons ⟨(b6,[b0, b1, b2, b4, b5, b7, b8, b9]), by decide, state253⟩ (.cons ⟨(b7,[b0, b1, b2, b4, b5, b6, b8, b9]), by decide, state260⟩ (.cons ⟨(b7,[b0, b1, b2, b4, b5, b6, b8, b9]), by decide, state261⟩ (.cons ⟨(b9,[b0, b1, b2, b4, b5, b6, b7, b8]), by decide, state268⟩ .nil)))))))))

private theorem state270 : ¬W [a0, a1, a2, a4, a5, a6, a7, a8, a9, a10] [b0, b1, b2, b4, b5, b6, b7, b8, b9, b10] 13010 :=
  trim [0, 1, 2, 4, 5, 6, 7, 8] (by decide) state269

private theorem state271 : ¬W [a0, a1, a2, a3, a5, a6, a7, a8, a9, a10] [b0, b1, b2, b3, b5, b6, b7, b8, b9, b10] 5503 :=
  trim [2] (by decide) state69

private theorem state272 : ¬W [a0, a1, a2, a3, a4, a6, a7, a8, a9, a10] [b0, b1, b2, b3, b4, b6, b7, b8, b9, b10] 3327 :=
  trim [0] (by decide) state156

private theorem state273 : ¬W [a0, a1, a2, a3, a4, a5, a7, a8, a9, a10] [b0, b1, b2, b3, b4, b5, b7, b8, b9, b10] 1 :=
  trim [0] (by decide) state161

private theorem state274 : ¬W [a0, a1, a2, a3, a4, a5, a6, a8, a9, a10] [b0, b1, b2, b3, b4, b5, b6, b8, b9, b10] 12503 :=
  trim [0, 1, 2, 4, 5, 6] (by decide) state259

private theorem state275 : ¬W [a0, a1, a2, a3, a4, a5, a6, a7, a9, a10] [b0, b1, b2, b3, b4, b5, b6, b8, b9, b10] 12503 :=
  trim [0, 1, 2, 4, 5, 6] (by decide) state259

private theorem state276 : ¬W [a0, a1, a2, a3, a4, a5, a6, a7, a8, a10] [b0, b1, b2, b3, b4, b5, b6, b7, b8, b10] 12906 :=
  trim [0, 1, 2, 4, 5, 6] (by decide) state267

private theorem state277 : ¬W [a0, a1, a2, a4, a5, a6] [b0, b1, b2, b4, b5, b6] 12882 :=
  defense (by decide) (.cons ⟨(b0,[b1, b2, b4, b5, b6]), by decide, state266⟩ (.cons ⟨(b1,[b0, b2, b4, b5, b6]), by decide, state163⟩ (.cons ⟨(b2,[b0, b1, b4, b5, b6]), by decide, state255⟩ (.cons ⟨(b4,[b0, b1, b2, b5, b6]), by decide, state256⟩ (.cons ⟨(b5,[b0, b1, b2, b4, b6]), by decide, state257⟩ (.cons ⟨(b6,[b0, b1, b2, b4, b5]), by decide, state258⟩ .nil))))))

private theorem state278 : ¬W [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] 12882 :=
  trim [0, 1, 2, 4, 5, 6] (by decide) state277

private theorem state279 : ¬W [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10] 13034 :=
  defense (by decide) (.cons ⟨(b0,[b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]), by decide, state154⟩ (.cons ⟨(b1,[b0, b2, b3, b4, b5, b6, b7, b8, b9, b10]), by decide, state164⟩ (.cons ⟨(b2,[b0, b1, b3, b4, b5, b6, b7, b8, b9, b10]), by decide, state165⟩ (.cons ⟨(b3,[b0, b1, b2, b4, b5, b6, b7, b8, b9, b10]), by decide, state270⟩ (.cons ⟨(b4,[b0, b1, b2, b3, b5, b6, b7, b8, b9, b10]), by decide, state271⟩ (.cons ⟨(b5,[b0, b1, b2, b3, b4, b6, b7, b8, b9, b10]), by decide, state272⟩ (.cons ⟨(b6,[b0, b1, b2, b3, b4, b5, b7, b8, b9, b10]), by decide, state273⟩ (.cons ⟨(b7,[b0, b1, b2, b3, b4, b5, b6, b8, b9, b10]), by decide, state274⟩ (.cons ⟨(b7,[b0, b1, b2, b3, b4, b5, b6, b8, b9, b10]), by decide, state275⟩ (.cons ⟨(b9,[b0, b1, b2, b3, b4, b5, b6, b7, b8, b10]), by decide, state276⟩ (.cons ⟨(b10,[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]), by decide, state278⟩ .nil)))))))))))

/-- These are the physical cut bounds. A stem has one more green edge than its bound. -/
def position : NormalGarden.Position :=
  ⟨[26068, 17766912, 18753792, 19741272, 20711968, 21710336, 22697216, 23684722, 24643072, 24643080, 25624872, 26607960],
   [0, 17770753, 18758145, 19744265, 20712017, 21714177, 22701569, 23691261, 24643153, 24643105, 25624875, 26607963], []⟩

private theorem simulation : W leftHand rightHand 13034 ↔ NormalGarden.Win position :=
  draw_correct (w:=4) (d:=14) (h:=24) (z:=13034) (xs:=leftHand) (ys:=rightHand)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- With an existential variable first, only Right wins (class R). -/
theorem outcome : ¬NormalGarden.Win position ∧ NormalGarden.Win (GardenQBF.flip position) :=
  ⟨fun h => state279 (simulation.2 h),
   right_starts 26607963 (by decide) (by decide) (by decide)⟩

end UnaryGarden.Examples.EA
