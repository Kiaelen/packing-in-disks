import Arithmetic

namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

private theorem fragment7 : CheckedE 5311957830350097 5326390480595157 := .leaf (by decide +kernel)
private theorem fragment8 : CheckedE 5326390480595157 5341485566935449 := .leaf (by decide +kernel)
private theorem fragment9 : CheckedE 5311957830350097 5341485566935449 := .cut 5326390480595157 fragment7 fragment8
private theorem fragment10 : CheckedE 5341485566935449 5357273494152687 := .leaf (by decide +kernel)
private theorem fragment11 : CheckedE 5357273494152687 5373755226765212 := .leaf (by decide +kernel)
private theorem fragment12 : CheckedE 5341485566935449 5373755226765212 := .cut 5357273494152687 fragment10 fragment11
private theorem fragment13 : CheckedE 5311957830350097 5373755226765212 := .cut 5341485566935449 fragment9 fragment12
private theorem fragment14 : CheckedE 5373755226765212 5390912967941921 := .leaf (by decide +kernel)
private theorem fragment15 : CheckedE 5390912967941921 5408556621710548 := .leaf (by decide +kernel)
private theorem fragment16 : CheckedE 5373755226765212 5408556621710548 := .cut 5390912967941921 fragment14 fragment15
private theorem fragment17 : CheckedE 5408556621710548 5427165162794646 := .leaf (by decide +kernel)
private theorem fragment18 : CheckedE 5427165162794646 5446391565594426 := .leaf (by decide +kernel)
private theorem fragment19 : CheckedE 5408556621710548 5446391565594426 := .cut 5427165162794646 fragment17 fragment18
private theorem fragment20 : CheckedE 5373755226765212 5446391565594426 := .cut 5408556621710548 fragment16 fragment19
private theorem fragment21 : CheckedE 5311957830350097 5446391565594426 := .cut 5373755226765212 fragment13 fragment20
private theorem fragment22 : CheckedE 5446391565594426 5466031035641856 := .leaf (by decide +kernel)
private theorem fragment23 : CheckedE 5466031035641856 5485900655728904 := .leaf (by decide +kernel)
private theorem fragment24 : CheckedE 5446391565594426 5485900655728904 := .cut 5466031035641856 fragment22 fragment23
private theorem fragment25 : CheckedE 5485900655728904 5505692660112486 := .leaf (by decide +kernel)
private theorem fragment26 : CheckedE 5505692660112486 5526489727218670 := .leaf (by decide +kernel)
private theorem fragment27 : CheckedE 5485900655728904 5526489727218670 := .cut 5505692660112486 fragment25 fragment26
private theorem fragment28 : CheckedE 5446391565594426 5526489727218670 := .cut 5485900655728904 fragment24 fragment27
private theorem fragment29 : CheckedE 5526489727218670 5547428961775775 := .leaf (by decide +kernel)
private theorem fragment30 : CheckedE 5547428961775775 5568449990217868 := .leaf (by decide +kernel)
private theorem fragment31 : CheckedE 5526489727218670 5568449990217868 := .cut 5547428961775775 fragment29 fragment30
private theorem fragment32 : CheckedE 5568449990217868 5589327320223344 := .leaf (by decide +kernel)
private theorem fragment33 : CheckedE 5589327320223344 5610265814281569 := .leaf (by decide +kernel)
private theorem fragment34 : CheckedE 5610265814281569 5631224756087897 := .leaf (by decide +kernel)
private theorem fragment35 : CheckedE 5589327320223344 5631224756087897 := .cut 5610265814281569 fragment33 fragment34
private theorem fragment36 : CheckedE 5568449990217868 5631224756087897 := .cut 5589327320223344 fragment32 fragment35
private theorem fragment37 : CheckedE 5526489727218670 5631224756087897 := .cut 5568449990217868 fragment31 fragment36
private theorem fragment38 : CheckedE 5446391565594426 5631224756087897 := .cut 5526489727218670 fragment28 fragment37
private theorem fragment39 : CheckedE 5311957830350097 5631224756087897 := .cut 5446391565594426 fragment21 fragment38
private theorem fragment40 : CheckedE 5631224756087897 5652224633327440 := .leaf (by decide +kernel)
private theorem fragment41 : CheckedE 5652224633327440 5673327049030065 := .leaf (by decide +kernel)
private theorem fragment42 : CheckedE 5631224756087897 5673327049030065 := .cut 5652224633327440 fragment40 fragment41
private theorem fragment43 : CheckedE 5673327049030065 5694594327355366 := .leaf (by decide +kernel)
private theorem fragment44 : CheckedE 5694594327355366 5716090062772051 := .leaf (by decide +kernel)
private theorem fragment45 : CheckedE 5673327049030065 5716090062772051 := .cut 5694594327355366 fragment43 fragment44
private theorem fragment46 : CheckedE 5631224756087897 5716090062772051 := .cut 5673327049030065 fragment42 fragment45
private theorem fragment47 : CheckedE 5716090062772051 5737837701338149 := .leaf (by decide +kernel)
private theorem fragment48 : CheckedE 5737837701338149 5759882670900267 := .leaf (by decide +kernel)
private theorem fragment49 : CheckedE 5716090062772051 5759882670900267 := .cut 5737837701338149 fragment47 fragment48
private theorem fragment50 : CheckedE 5759882670900267 5782250564821205 := .leaf (by decide +kernel)
private theorem fragment51 : CheckedE 5782250564821205 5804967957084657 := .leaf (by decide +kernel)
private theorem fragment52 : CheckedE 5804967957084657 5828040308602225 := .leaf (by decide +kernel)
private theorem fragment53 : CheckedE 5782250564821205 5828040308602225 := .cut 5804967957084657 fragment51 fragment52
private theorem fragment54 : CheckedE 5759882670900267 5828040308602225 := .cut 5782250564821205 fragment50 fragment53
private theorem fragment55 : CheckedE 5716090062772051 5828040308602225 := .cut 5759882670900267 fragment49 fragment54
private theorem fragment56 : CheckedE 5631224756087897 5828040308602225 := .cut 5716090062772051 fragment46 fragment55
private theorem fragment57 : CheckedE 5828040308602225 5851473165612255 := .leaf (by decide +kernel)
private theorem fragment58 : CheckedE 5851473165612255 5875272161013066 := .leaf (by decide +kernel)
private theorem fragment59 : CheckedE 5828040308602225 5875272161013066 := .cut 5851473165612255 fragment57 fragment58
private theorem fragment60 : CheckedE 5875272161013066 5899443015717014 := .leaf (by decide +kernel)
private theorem fragment61 : CheckedE 5899443015717014 5923944331325117 := .leaf (by decide +kernel)
private theorem fragment62 : CheckedE 5875272161013066 5923944331325117 := .cut 5899443015717014 fragment60 fragment61
private theorem fragment63 : CheckedE 5828040308602225 5923944331325117 := .cut 5875272161013066 fragment59 fragment62
private theorem fragment64 : CheckedE 5923944331325117 5948732771725502 := .leaf (by decide +kernel)
private theorem fragment65 : CheckedE 5948732771725502 5973787494200500 := .leaf (by decide +kernel)
private theorem fragment66 : CheckedE 5923944331325117 5973787494200500 := .cut 5948732771725502 fragment64 fragment65
private theorem fragment67 : CheckedE 5973787494200500 5998842216675498 := .leaf (by decide +kernel)
private theorem fragment68 : CheckedE 5998842216675498 6024728834232673 := .leaf (by decide +kernel)
private theorem fragment69 : CheckedE 6024728834232673 6051045210089136 := .leaf (by decide +kernel)
private theorem fragment70 : CheckedE 5998842216675498 6051045210089136 := .cut 6024728834232673 fragment68 fragment69
private theorem fragment71 : CheckedE 5973787494200500 6051045210089136 := .cut 5998842216675498 fragment67 fragment70
private theorem fragment72 : CheckedE 5923944331325117 6051045210089136 := .cut 5973787494200500 fragment66 fragment71
private theorem fragment73 : CheckedE 5828040308602225 6051045210089136 := .cut 5923944331325117 fragment63 fragment72
private theorem fragment74 : CheckedE 5631224756087897 6051045210089136 := .cut 5828040308602225 fragment56 fragment73
theorem treeE5_1 : CheckedE 5311957830350097 6051045210089136 := .cut 5631224756087897 fragment39 fragment74

end Twelve.Ang
