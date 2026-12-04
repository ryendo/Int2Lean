function intval2lean_write_value(fid, x, layout)
% Write a table body for an INTLAB intval or a GNU Octave infsup interval.
% Use 'dense' (default) for a matrix or 'interval' for a scalar bound.
if nargin < 3
    layout = 'dense';
end
if isa(x, 'intval') && isreal(x)
    lo = x.inf;
    hi = x.sup;
elseif isa(x, 'infsup')
    lo = inf(x);
    hi = sup(x);
else
    error('Expected a real INTLAB intval or Octave infsup interval.');
end
if ~isa(lo, 'double') || ~isa(hi, 'double') || ~ismatrix(lo) || isempty(lo)
    error('Expected a nonempty matrix of binary64 bounds.');
end
if any(~isfinite(lo(:))) || any(~isfinite(hi(:))) || any(lo(:) > hi(:))
    error('Expected finite, ordered bounds.');
end

switch layout
    case 'interval'
        if ~isscalar(lo)
            error('An interval result must be scalar.');
        end
        fprintf(fid, 'format = "interval"\nvalue = ');
        write_box(fid, lo, hi);
        fprintf(fid, '\n');
    case 'dense'
        fprintf(fid, 'format = "dense"\nvalues = [\n');
        for i = 1:size(lo, 1)
            if i > 1, fprintf(fid, ',\n'); end
            fprintf(fid, '  [');
            for j = 1:size(lo, 2)
                if j > 1, fprintf(fid, ', '); end
                write_box(fid, lo(i,j), hi(i,j));
            end
            fprintf(fid, ']');
        end
        fprintf(fid, '\n]\n');
    otherwise
        error('Expected dense or interval layout.');
end
end

function write_box(fid, lo, hi)
fprintf(fid, '["f64:%s", "f64:%s"]', num2hex(full(lo)), num2hex(full(hi)));
end
