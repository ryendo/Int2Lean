function intval2lean_write_product(path, A, B, C, name)
% Export A, B and a proposed enclosure C of A*B as an Intval2Lean claim.
if isempty(regexp(name, '\A[A-Za-z][A-Za-z0-9_]*\z', 'once'))
    error('Use a certificate name made of ASCII letters, digits and underscores starting with a letter.');
end
if isfolder(path), error('Expected a file path for the product claim.'); end
folder = fileparts(path);
if isempty(folder), folder = '.'; end
temporary = tempname(folder);
[fid, message] = fopen(temporary, 'wt');
if fid == -1, error('%s', message); end

try
    write_claim(fid, A, B, C, name);
catch failure
    fclose(fid);
    delete(temporary);
    rethrow(failure);
end
if fclose(fid) ~= 0
    delete(temporary);
    error('Could not finish writing the product claim.');
end
[ok, message] = movefile(temporary, path, 'f');
if ~ok
    delete(temporary);
    error('%s', message);
end
end

function write_claim(fid, A, B, C, name)
fprintf(fid, 'operation = "mul"\nname = "%s"\n', name);
keys = {'A', 'B', 'result'};
values = {A, B, C};
for k = 1:numel(keys)
    fprintf(fid, '[%s]\n', keys{k});
    intval2lean_write_value(fid, values{k});
end
end
