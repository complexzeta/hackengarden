"""Run from this directory after compiling check_final_garden.cpp to garden_check."""
from pathlib import Path
from subprocess import check_output
from unary_garden import garden

clauses=[[1,2],[-1,-2]]
for prefix in ('EA','AE'):
    red,blue=garden(prefix,clauses)
    data=' '.join(map(str,[len(red),*red,*blue]))
    out=check_output([str(Path('garden_check').resolve())],input=data,text=True)
    left_start,right_start=map(int,out.split())
    assert (left_start,right_start) == ((512,0) if prefix=='EA' else (0,0))
    print(prefix, len(red)+len(blue),'flowers;', 'thresholds', left_start,right_start)
